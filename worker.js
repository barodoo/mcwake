/**
 * AFKBOT — Minecraft Java 26.2 client for Cloudflare Workers.
 *
 * Features:
 *  - Real TCP Minecraft client using cloudflare:sockets.
 *  - Handshake, Login Start, Encryption (AES-128-CFB8 + RSA PKCS#1 v1.5),
 *    Compression, Login Success, Configuration, Play.
 *  - Keepalive responses in Configuration and Play.
 *  - Durable Object ownership, reconnect loop, HTTP control endpoints.
 *
 * Requirements:
 *  - Workers Free plan or Paid plan.
 *  - Compatibility flag: nodejs_compat.
 *  - Durable Object binding named AFKBOT.
 */

import { connect } from "cloudflare:sockets";
import crypto from "node:crypto";
import zlib from "node:zlib";

const SERVER_HOST = "mc.seatrident.ir";
const SERVER_PORT = 25565;
const PROTOCOL_VERSION = 776; // Minecraft Java 26.2
const BOT_USERNAME = "AFKBOT";

// Login state packet IDs (clientbound/serverbound)
const LOGIN_CB_DISCONNECT = 0x00;
const LOGIN_CB_ENCRYPTION_REQUEST = 0x01;
const LOGIN_CB_LOGIN_SUCCESS = 0x02;
const LOGIN_CB_SET_COMPRESSION = 0x03;
const LOGIN_CB_LOGIN_PLUGIN_REQUEST = 0x04;

const LOGIN_SB_LOGIN_START = 0x00;
const LOGIN_SB_ENCRYPTION_RESPONSE = 0x01;
const LOGIN_SB_LOGIN_PLUGIN_RESPONSE = 0x02;
const LOGIN_SB_LOGIN_ACKNOWLEDGED = 0x03;

// Configuration state packet IDs
const CONFIG_CB_COOKIE_REQUEST = 0x00;
const CONFIG_CB_PLUGIN_MESSAGE = 0x01;
const CONFIG_CB_DISCONNECT = 0x02;
const CONFIG_CB_FINISH_CONFIGURATION = 0x03;
const CONFIG_CB_KEEP_ALIVE = 0x04;
const CONFIG_CB_PING = 0x05;
const CONFIG_CB_RESET_CHAT = 0x06;
const CONFIG_CB_REGISTRY_DATA = 0x07;
const CONFIG_CB_REMOVE_RESOURCE_PACK = 0x08;
const CONFIG_CB_ADD_RESOURCE_PACK = 0x09;
const CONFIG_CB_STORE_COOKIE = 0x0a;
const CONFIG_CB_TRANSFER = 0x0b;
const CONFIG_CB_FEATURE_FLAGS = 0x0c;
const CONFIG_CB_UPDATE_TAGS = 0x0d;
const CONFIG_CB_KNOWN_PACKS = 0x0e;
const CONFIG_CB_CUSTOM_REPORT_DETAILS = 0x0f;
const CONFIG_CB_SERVER_LINKS = 0x10;

const CONFIG_SB_CLIENT_INFORMATION = 0x00;
const CONFIG_SB_COOKIE_RESPONSE = 0x01;
const CONFIG_SB_PLUGIN_MESSAGE = 0x02;
const CONFIG_SB_ACKNOWLEDGE_FINISH_CONFIGURATION = 0x03;
const CONFIG_SB_KEEP_ALIVE = 0x04;
const CONFIG_SB_PONG = 0x05;
const CONFIG_SB_RESOURCE_PACK_RESPONSE = 0x06;
const CONFIG_SB_KNOWN_PACKS = 0x07;

// Play state keepalive IDs.
// These are the most likely 26.2 IDs. If your server kicks the bot for
// keepalive timeout, inspect the logs and adjust.
const PLAY_CB_KEEP_ALIVE_IDS = new Set([0x2c, 0x26, 0x2d, 0x2b]);
const PLAY_SB_KEEP_ALIVE = 0x1a;

// ---------------------------------------------------------------------------
// Binary helpers
// ---------------------------------------------------------------------------

function concat(...arrays) {
  const total = arrays.reduce((n, a) => n + a.length, 0);
  const out = new Uint8Array(total);
  let offset = 0;
  for (const a of arrays) {
    out.set(a, offset);
    offset += a.length;
  }
  return out;
}

function writeVarInt(value) {
  const bytes = [];
  let v = value;
  while (true) {
    let b = v & 0x7f;
    v >>>= 7;
    if (v !== 0) b |= 0x80;
    bytes.push(b);
    if (v === 0) break;
  }
  return Uint8Array.from(bytes);
}

function readVarInt(buf, offset = 0) {
  let value = 0;
  let pos = 0;
  while (true) {
    if (offset + pos >= buf.length) return null; // incomplete
    const b = buf[offset + pos];
    value |= (b & 0x7f) << (7 * pos);
    pos++;
    if (pos > 5) throw new Error("VarInt too big");
    if ((b & 0x80) === 0) return { value, size: pos };
  }
}

function writeString(str) {
  const bytes = new TextEncoder().encode(str);
  return concat(writeVarInt(bytes.length), bytes);
}

function readString(buf, offset = 0) {
  const lenRes = readVarInt(buf, offset);
  if (!lenRes) return null;
  const start = offset + lenRes.size;
  const end = start + lenRes.value;
  if (end > buf.length) return null;
  return {
    value: new TextDecoder().decode(buf.slice(start, end)),
    size: lenRes.size + lenRes.value,
  };
}

function writeLong(value) {
  const buf = new Uint8Array(8);
  new DataView(buf.buffer).setBigInt64(0, BigInt(value), false);
  return buf;
}

function readLong(buf, offset = 0) {
  if (offset + 8 > buf.length) return null;
  return new DataView(buf.buffer, buf.byteOffset + offset, 8).getBigInt64(0, false);
}

function writeInt(value) {
  const buf = new Uint8Array(4);
  new DataView(buf.buffer).setInt32(0, value, false);
  return buf;
}

function readInt(buf, offset = 0) {
  if (offset + 4 > buf.length) return null;
  return new DataView(buf.buffer, buf.byteOffset + offset, 4).getInt32(0, false);
}

function uuidBytes() {
  // Offline UUID: MD5("OfflinePlayer:AFKBOT"), version 3 + variant bits.
  const md5 = crypto.createHash("md5").update(`OfflinePlayer:${BOT_USERNAME}`).digest();
  md5[6] = (md5[6] & 0x0f) | 0x30; // version 3
  md5[8] = (md5[8] & 0x3f) | 0x80; // variant
  return new Uint8Array(md5);
}

// ---------------------------------------------------------------------------
// Durable Object
// ---------------------------------------------------------------------------

export class AFKBot {
  constructor(state, env) {
    this.state = state;
    this.env = env;

    this.socket = null;
    this.reader = null;
    this.writer = null;
    this.readLoopPromise = null;

    this.buffer = new Uint8Array(0);
    this.connectionState = "DISCONNECTED";
    this.desiredRunning = false;
    this.connecting = false;

    this.compressionThreshold = -1;
    this.encryptionEnabled = false;
    this.cipher = null;
    this.decipher = null;

    this.lastError = null;
    this.connectedAt = null;
    this.lastPacketAt = null;
    this.username = null;
    this.writeQueue = Promise.resolve();

    this.state.blockConcurrencyWhile(async () => {
      this.desiredRunning = (await this.state.storage.get("running")) === true;
      if (this.desiredRunning) {
        this.connect().catch((err) => this.log("initial connect failed", err));
      }
      await this.scheduleAlarm();
    });
  }

  // ------------------------- HTTP control -------------------------

  async fetch(request) {
    const url = new URL(request.url);

    if (url.pathname === "/start") return this.start();
    if (url.pathname === "/stop") return this.stop();
    if (url.pathname === "/status") return this.status();

    return new Response(
      JSON.stringify({
        ok: false,
        error: "Use /start, /stop, or /status",
      }),
      { status: 404, headers: { "content-type": "application/json" } }
    );
  }

  async start() {
    await this.state.storage.put("running", true);
    this.desiredRunning = true;
    this.lastError = null;

    if (this.connectionState !== "CONNECTED" && this.connectionState !== "CONNECTING") {
      await this.connect();
    }

    await this.scheduleAlarm();
    return this.status();
  }

  async stop() {
    await this.state.storage.put("running", false);
    this.desiredRunning = false;
    await this.closeSocket("stopped by user");
    await this.state.storage.deleteAlarm();
    return this.status();
  }

  status() {
    return new Response(
      JSON.stringify({
        ok: true,
        state: this.connectionState,
        running: this.desiredRunning,
        connected: this.connectionState === "PLAY" || this.connectionState === "CONFIGURATION",
        username: this.username,
        connectedAt: this.connectedAt,
        lastPacketAt: this.lastPacketAt,
        lastError: this.lastError,
        compression: this.compressionThreshold,
        encryption: this.encryptionEnabled,
      }),
      { headers: { "content-type": "application/json" } }
    );
  }

  // ------------------------- Lifecycle -------------------------

  async alarm() {
    if (this.desiredRunning && this.connectionState === "DISCONNECTED") {
      this.log("alarm: attempting reconnect");
      await this.connect();
    }
    await this.scheduleAlarm();
  }

  async scheduleAlarm() {
    const when = Date.now() + 30_000;
    await this.state.storage.setAlarm(when);
  }

  async closeSocket(reason) {
    this.log("closing socket", reason);
    try {
      if (this.reader) this.reader.releaseLock();
    } catch {}
    try {
      if (this.writer) this.writer.releaseLock();
    } catch {}
    try {
      if (this.socket) await this.socket.close();
    } catch {}

    this.socket = null;
    this.reader = null;
    this.writer = null;
    this.connectionState = "DISCONNECTED";
    this.encryptionEnabled = false;
    this.cipher = null;
    this.decipher = null;
    this.compressionThreshold = -1;
    this.buffer = new Uint8Array(0);
  }

  async connect() {
    if (this.connecting) return;
    if (this.connectionState === "CONNECTED" || this.connectionState === "CONNECTING") return;

    this.connecting = true;
    this.connectionState = "CONNECTING";
    this.lastError = null;
    this.buffer = new Uint8Array(0);
    this.compressionThreshold = -1;
    this.encryptionEnabled = false;
    this.cipher = null;
    this.decipher = null;

    try {
      this.log(`connecting to ${SERVER_HOST}:${SERVER_PORT}`);
      this.socket = connect({ hostname: SERVER_HOST, port: SERVER_PORT });
      this.reader = this.socket.readable.getReader();
      this.writer = this.socket.writable.getWriter();

      this.socket.closed
        .then(() => this.onSocketClosed("socket closed"))
        .catch((err) => this.onSocketClosed("socket closed with error", err));

      this.readLoopPromise = this.readLoop();

      // Handshake + Login Start
      await this.sendHandshake();
      await this.sendLoginStart();
      this.connectionState = "LOGIN";
      this.connectedAt = Date.now();
    } catch (err) {
      this.lastError = String(err);
      this.log("connect failed", err);
      await this.closeSocket("connect failed");
      if (this.desiredRunning) {
        await this.state.storage.setAlarm(Date.now() + 5_000);
      }
    } finally {
      this.connecting = false;
    }
  }

  onSocketClosed(reason, err) {
    if (this.connectionState === "DISCONNECTED") return;
    this.log("socket closed", reason, err);
    this.lastError = err ? String(err) : reason;
    this.connectionState = "DISCONNECTED";
    this.connectedAt = null;
    this.username = null;

    if (this.desiredRunning) {
      this.state.storage.setAlarm(Date.now() + 5_000).catch(() => {});
    }
  }

  // ------------------------- Read loop -------------------------

  async readLoop() {
    try {
      while (true) {
        const { value, done } = await this.reader.read();
        if (done) break;
        if (value) await this.onData(value);
      }
    } catch (err) {
      this.log("read loop error", err);
      this.lastError = String(err);
    } finally {
      this.onSocketClosed("read loop ended");
    }
  }

  async onData(chunk) {
    let data = chunk;
    if (this.encryptionEnabled && this.decipher) {
      data = this.decipher.update(data);
    }

    this.buffer = concat(this.buffer, data);
    await this.processBuffer();
  }

  async processBuffer() {
    while (true) {
      const lenRes = readVarInt(this.buffer, 0);
      if (!lenRes) break;

      const packetLength = lenRes.value;
      const frameStart = lenRes.size;
      const frameEnd = frameStart + packetLength;
      if (frameEnd > this.buffer.length) break;

      const frame = this.buffer.slice(frameStart, frameEnd);
      this.buffer = this.buffer.slice(frameEnd);

      let payload;
      if (this.compressionThreshold >= 0) {
        const dataLenRes = readVarInt(frame, 0);
        if (!dataLenRes) throw new Error("malformed compressed frame: missing data length");
        const dataLength = dataLenRes.value;
        const compressed = frame.slice(dataLenRes.size);

        if (dataLength === 0) {
          payload = compressed;
        } else {
          payload = new Uint8Array(zlib.inflateSync(compressed));
          if (payload.length !== dataLength) {
            this.log(`warning: decompressed length ${payload.length} != expected ${dataLength}`);
          }
        }
      } else {
        payload = frame;
      }

      const idRes = readVarInt(payload, 0);
      if (!idRes) throw new Error("malformed packet: missing packet id");
      const packetId = idRes.value;
      const packetData = payload.slice(idRes.size);

      this.lastPacketAt = Date.now();
      await this.handlePacket(packetId, packetData);
    }
  }

  // ------------------------- Packet handling -------------------------

  async handlePacket(packetId, data) {
    const state = this.connectionState;

    if (state === "LOGIN") {
      return this.handleLoginPacket(packetId, data);
    }
    if (state === "CONFIGURATION") {
      return this.handleConfigurationPacket(packetId, data);
    }
    if (state === "PLAY") {
      return this.handlePlayPacket(packetId, data);
    }
  }

  async handleLoginPacket(packetId, data) {
    if (packetId === LOGIN_CB_DISCONNECT) {
      const reason = this.parseJsonString(data);
      this.lastError = `login disconnect: ${reason}`;
      this.log("login disconnect", reason);
      await this.closeSocket("login disconnect");
      return;
    }

    if (packetId === LOGIN_CB_ENCRYPTION_REQUEST) {
      return this.handleEncryptionRequest(data);
    }

    if (packetId === LOGIN_CB_SET_COMPRESSION) {
      const res = readVarInt(data, 0);
      if (!res) throw new Error("malformed Set Compression");
      this.compressionThreshold = res.value;
      this.log(`compression enabled, threshold=${this.compressionThreshold}`);
      return;
    }

    if (packetId === LOGIN_CB_LOGIN_SUCCESS) {
      this.username = this.parseLoginSuccessUsername(data);
      this.log(`login success: ${this.username}`);
      await this.sendPacket(LOGIN_SB_LOGIN_ACKNOWLEDGED, new Uint8Array(0));
      this.connectionState = "CONFIGURATION";
      await this.sendClientInformation();
      return;
    }

    if (packetId === LOGIN_CB_LOGIN_PLUGIN_REQUEST) {
      const msgIdRes = readVarInt(data, 0);
      if (msgIdRes) {
        await this.sendPacket(
          LOGIN_SB_LOGIN_PLUGIN_RESPONSE,
          concat(writeVarInt(msgIdRes.value), Uint8Array.of(0)) // successful=false
        );
      }
      return;
    }

    this.log(`unhandled LOGIN packet 0x${packetId.toString(16)} (${data.length} bytes)`);
  }

  async handleConfigurationPacket(packetId, data) {
    if (packetId === CONFIG_CB_DISCONNECT) {
      const reason = this.parseJsonString(data);
      this.lastError = `configuration disconnect: ${reason}`;
      this.log("configuration disconnect", reason);
      await this.closeSocket("configuration disconnect");
      return;
    }

    if (packetId === CONFIG_CB_FINISH_CONFIGURATION) {
      await this.sendPacket(CONFIG_SB_ACKNOWLEDGE_FINISH_CONFIGURATION, new Uint8Array(0));
      this.connectionState = "PLAY";
      this.log("entered PLAY state");
      return;
    }

    if (packetId === CONFIG_CB_KEEP_ALIVE) {
      const id = readLong(data, 0);
      if (id === null) throw new Error("malformed configuration keepalive");
      await this.sendPacket(CONFIG_SB_KEEP_ALIVE, writeLong(id));
      return;
    }

    if (packetId === CONFIG_CB_PING) {
      const id = readInt(data, 0);
      if (id === null) throw new Error("malformed configuration ping");
      await this.sendPacket(CONFIG_SB_PONG, writeInt(id));
      return;
    }

    if (packetId === CONFIG_CB_ADD_RESOURCE_PACK) {
      // UUID (16) + URL String + Hash String + Forced Boolean + Prompt Optional
      if (data.length >= 16) {
        const uuid = data.slice(0, 16);
        // Status 1 = declined
        await this.sendPacket(CONFIG_SB_RESOURCE_PACK_RESPONSE, concat(uuid, writeVarInt(1)));
      }
      return;
    }

    if (packetId === CONFIG_CB_KNOWN_PACKS) {
      // Respond with zero known packs.
      await this.sendPacket(CONFIG_SB_KNOWN_PACKS, writeVarInt(0));
      return;
    }

    if (
      packetId === CONFIG_CB_REGISTRY_DATA ||
      packetId === CONFIG_CB_FEATURE_FLAGS ||
      packetId === CONFIG_CB_UPDATE_TAGS ||
      packetId === CONFIG_CB_PLUGIN_MESSAGE ||
      packetId === CONFIG_CB_COOKIE_REQUEST ||
      packetId === CONFIG_CB_RESET_CHAT ||
      packetId === CONFIG_CB_STORE_COOKIE ||
      packetId === CONFIG_CB_TRANSFER ||
      packetId === CONFIG_CB_CUSTOM_REPORT_DETAILS ||
      packetId === CONFIG_CB_SERVER_LINKS ||
      packetId === CONFIG_CB_REMOVE_RESOURCE_PACK
    ) {
      // Safe to ignore for an AFK bot.
      return;
    }

    this.log(`unhandled CONFIGURATION packet 0x${packetId.toString(16)} (${data.length} bytes)`);
  }

  async handlePlayPacket(packetId, data) {
    if (PLAY_CB_KEEP_ALIVE_IDS.has(packetId) && data.length === 8) {
      const id = readLong(data, 0);
      if (id !== null) {
        await this.sendPacket(PLAY_SB_KEEP_ALIVE, writeLong(id));
      }
      return;
    }

    // Play disconnect ID varies. Try to detect a JSON disconnect reason.
    if (data.length > 0 && data[0] === 0x7b && data[data.length - 1] === 0x7d) {
      const reason = this.parseJsonString(data);
      if (reason) {
        this.lastError = `play disconnect: ${reason}`;
        this.log("play disconnect", reason);
        await this.closeSocket("play disconnect");
        return;
      }
    }

    // Ignore all other play packets (chunks, entities, chat, etc.).
    this.log(`PLAY packet 0x${packetId.toString(16)} ignored (${data.length} bytes)`);
  }

  // ------------------------- Login steps -------------------------

  async sendHandshake() {
    const payload = concat(
      writeVarInt(PROTOCOL_VERSION),
      writeString(SERVER_HOST),
      Uint8Array.of((SERVER_PORT >> 8) & 0xff, SERVER_PORT & 0xff),
      writeVarInt(2) // next state: login
    );
    await this.sendPacketRaw(0x00, payload, { encrypt: false, compress: false });
  }

  async sendLoginStart() {
    const payload = concat(
      writeString(BOT_USERNAME),
      uuidBytes()
    );
    await this.sendPacketRaw(LOGIN_SB_LOGIN_START, payload, { encrypt: false, compress: false });
  }

  async handleEncryptionRequest(data) {
    let offset = 0;

    const serverIdRes = readString(data, offset);
    if (!serverIdRes) throw new Error("malformed encryption request: server id");
    offset += serverIdRes.size;
    this.log(`encryption request serverId=${serverIdRes.value}`);

    const pubKeyLenRes = readVarInt(data, offset);
    if (!pubKeyLenRes) throw new Error("malformed encryption request: public key length");
    offset += pubKeyLenRes.size;
    const publicKey = data.slice(offset, offset + pubKeyLenRes.value);
    offset += pubKeyLenRes.value;

    const verifyTokenLenRes = readVarInt(data, offset);
    if (!verifyTokenLenRes) throw new Error("malformed encryption request: verify token length");
    offset += verifyTokenLenRes.size;
    const verifyToken = data.slice(offset, offset + verifyTokenLenRes.value);
    offset += verifyTokenLenRes.value;

    let shouldAuthenticate = true;
    if (offset < data.length) {
      shouldAuthenticate = data[offset] === 1;
      offset += 1;
    }

    if (shouldAuthenticate) {
      this.log(
        "WARNING: server requested Mojang session authentication. " +
          "The bot has no Microsoft account token. Login will fail unless your plugin bypasses session verification."
      );
    }

    const sharedSecret = crypto.randomBytes(16);

    const publicKeyObj = crypto.createPublicKey({
      key: publicKey,
      format: "der",
      type: "spki",
    });

    const encryptedSecret = crypto.publicEncrypt(
      { key: publicKeyObj, padding: crypto.constants.RSA_PKCS1_PADDING },
      sharedSecret
    );

    const encryptedToken = crypto.publicEncrypt(
      { key: publicKeyObj, padding: crypto.constants.RSA_PKCS1_PADDING },
      verifyToken
    );

    const response = concat(
      writeVarInt(encryptedSecret.length),
      encryptedSecret,
      writeVarInt(encryptedToken.length),
      encryptedToken
    );

    // Encryption Response is sent unencrypted.
    await this.sendPacketRaw(LOGIN_SB_ENCRYPTION_RESPONSE, response, {
      encrypt: false,
      compress: false,
    });

    this.cipher = crypto.createCipheriv("aes-128-cfb8", sharedSecret, sharedSecret);
    this.decipher = crypto.createDecipheriv("aes-128-cfb8", sharedSecret, sharedSecret);
    this.encryptionEnabled = true;
    this.log("encryption enabled (AES-128-CFB8)");
  }

  async sendClientInformation() {
    const payload = concat(
      writeString("en_us"),        // locale
      Uint8Array.of(8),            // view distance
      writeVarInt(0),              // chat mode: full
      Uint8Array.of(1),            // chat colors: true
      Uint8Array.of(0x7f),         // displayed skin parts
      writeVarInt(1),              // main hand: right
      Uint8Array.of(0),            // text filtering: false
      Uint8Array.of(1),            // allow server listings: true
      writeVarInt(0)               // particle status: all
    );
    await this.sendPacket(CONFIG_SB_CLIENT_INFORMATION, payload);
  }

  // ------------------------- Sending -------------------------

  async sendPacket(packetId, payload) {
    const packet = concat(writeVarInt(packetId), payload);

    let frame;
    if (this.compressionThreshold >= 0) {
      if (packet.length >= this.compressionThreshold) {
        const compressed = zlib.deflateSync(packet);
        const uncompressedLen = writeVarInt(packet.length);
        const outerLen = uncompressedLen.length + compressed.length;
        frame = concat(writeVarInt(outerLen), uncompressedLen, compressed);
      } else {
        frame = concat(writeVarInt(1 + packet.length), Uint8Array.of(0), packet);
      }
    } else {
      frame = concat(writeVarInt(packet.length), packet);
    }

    await this.sendFrame(frame);
  }

  async sendPacketRaw(packetId, payload, options = {}) {
    const packet = concat(writeVarInt(packetId), payload);
    const frame = concat(writeVarInt(packet.length), packet);
    await this.sendFrame(frame, options);
  }

  async sendFrame(frame, options = {}) {
    const encrypt = options.encrypt !== false && this.encryptionEnabled;
    let out = frame;

    if (encrypt && this.cipher) {
      out = this.cipher.update(out);
    }

    this.writeQueue = this.writeQueue
      .then(() => this.writer.write(out))
      .catch((err) => {
        this.log("write error", err);
        this.lastError = String(err);
      });

    await this.writeQueue;
  }

  // ------------------------- Parsing helpers -------------------------

  parseJsonString(data) {
    const strRes = readString(data, 0);
    if (!strRes) return "<malformed>";
    try {
      const obj = JSON.parse(strRes.value);
      return obj.text || obj.translate || strRes.value;
    } catch {
      return strRes.value;
    }
  }

  parseLoginSuccessUsername(data) {
    // Login Success: UUID (16 bytes), Username String, then properties/session data.
    if (data.length < 17) return "<unknown>";
    const nameRes = readString(data, 16);
    return nameRes ? nameRes.value : "<unknown>";
  }

  log(...args) {
    console.log(`[AFKBOT]`, ...args);
  }
}

// ---------------------------------------------------------------------------
// Worker entry
// ---------------------------------------------------------------------------

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    const id = env.AFKBOT.idFromName("singleton");
    const stub = env.AFKBOT.get(id);

    if (url.pathname === "/start" || url.pathname === "/stop" || url.pathname === "/status") {
      return stub.fetch(request);
    }

    return new Response(
      JSON.stringify({
        ok: true,
        endpoints: ["/start", "/stop", "/status"],
      }),
      { headers: { "content-type": "application/json" } }
    );
  },
};
