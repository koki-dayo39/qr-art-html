/*!
 * qrart.js — QRコードに絵・文字・絵文字を描くエンジン（ブラウザ / Node 両対応）
 *
 * 仕組み
 *  1. 自由ビット: 本文の後ろに終端子(0000)を置くと、リーダーはそこで読むのをやめる。
 *     それ以降のデータビットは何を入れても中身が変わらない「自由変数」になる。
 *  2. 線形代数: RS誤り訂正は GF(2) 上で線形なので、全モジュールが
 *     「自由ビットの XOR + 定数」で書ける。描きたいピクセルを優先度順に
 *     方程式として積み、ガウスの消去法で解く（マスクは 目標⊕マスク を解いて打ち消す）。
 *  3. 誤り訂正バジェット: 合わなかった符号語を、訂正能力の一部だけ使ってわざと上書きする。
 *  4. ハーフトーン: 1モジュールを3×3に割り、中心だけQRの値、周り8マスで絵を3倍解像度で描く。
 *     カラーは「明るさ」だけ制約して色相は自由。
 */
(function (root) {
  'use strict';

  // ------------------------------------------------------------ 規格テーブル
  const ECC = {
    L: [-1, 7, 10, 15, 20, 26, 18, 20, 24, 30, 18, 20, 24, 26, 30, 22, 24, 28, 30, 28, 28, 28, 28, 30, 30, 26, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
    M: [-1, 10, 16, 26, 18, 24, 16, 18, 22, 22, 26, 30, 22, 22, 24, 24, 28, 28, 26, 26, 26, 26, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28, 28],
    Q: [-1, 13, 22, 18, 26, 18, 24, 18, 22, 20, 24, 28, 26, 24, 20, 30, 24, 28, 28, 26, 30, 28, 30, 30, 30, 30, 28, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
    H: [-1, 17, 28, 22, 16, 22, 28, 26, 26, 24, 28, 24, 28, 22, 24, 24, 30, 28, 28, 26, 28, 30, 24, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30],
  };
  const NB = {
    L: [-1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 4, 4, 4, 4, 4, 6, 6, 6, 6, 7, 8, 8, 9, 9, 10, 12, 12, 12, 13, 14, 15, 16, 17, 18, 19, 19, 20, 21, 22, 24, 25],
    M: [-1, 1, 1, 1, 2, 2, 4, 4, 4, 5, 5, 5, 8, 9, 9, 10, 10, 11, 13, 14, 16, 17, 17, 18, 20, 21, 23, 25, 26, 28, 29, 31, 33, 35, 37, 38, 40, 43, 45, 47, 49],
    Q: [-1, 1, 1, 2, 2, 4, 4, 6, 6, 8, 8, 8, 10, 12, 16, 12, 17, 16, 18, 21, 20, 23, 23, 25, 27, 29, 34, 34, 35, 38, 40, 43, 45, 48, 51, 53, 56, 59, 62, 65, 68],
    H: [-1, 1, 1, 2, 4, 4, 4, 5, 6, 8, 8, 11, 11, 16, 16, 18, 16, 19, 21, 25, 25, 25, 34, 30, 32, 35, 37, 40, 42, 45, 48, 51, 54, 57, 60, 63, 66, 70, 74, 77, 81],
  };
  const FMT = { L: 1, M: 0, Q: 3, H: 2 };
  const MASKS = [
    (x, y) => (x + y) % 2 === 0,
    (x, y) => y % 2 === 0,
    (x, y) => x % 3 === 0,
    (x, y) => (x + y) % 3 === 0,
    (x, y) => (((x / 3) | 0) + ((y / 2) | 0)) % 2 === 0,
    (x, y) => (x * y) % 2 + (x * y) % 3 === 0,
    (x, y) => ((x * y) % 2 + (x * y) % 3) % 2 === 0,
    (x, y) => (((x + y) % 2) + (x * y) % 3) % 2 === 0,
  ];

  // ------------------------------------------------------------ GF(256) / RS
  const EXP = new Uint8Array(512), LOG = new Uint8Array(256);
  {
    let v = 1;
    for (let i = 0; i < 255; i++) { EXP[i] = v; LOG[v] = i; v <<= 1; if (v & 0x100) v ^= 0x11d; }
    for (let i = 255; i < 512; i++) EXP[i] = EXP[i - 255];
  }
  const gmul = (a, b) => (a === 0 || b === 0 ? 0 : EXP[LOG[a] + LOG[b]]);
  function rsGen(n) {
    let g = [1];
    for (let i = 0; i < n; i++) {
      const ng = new Array(g.length + 1).fill(0);
      for (let j = 0; j < g.length; j++) { ng[j] ^= g[j]; ng[j + 1] ^= gmul(g[j], EXP[i]); }
      g = ng;
    }
    return g;
  }
  function rsFeed(rem, byte, gen) {
    const n = rem.length, f = byte ^ rem[0], out = new Array(n);
    for (let j = 0; j < n - 1; j++) out[j] = rem[j + 1];
    out[n - 1] = 0;
    if (f) for (let j = 0; j < n; j++) out[j] ^= gmul(gen[j + 1], f);
    return out;
  }
  function rsRem(data, gen) {
    let rem = new Array(gen.length - 1).fill(0);
    for (const b of data) rem = rsFeed(rem, b, gen);
    return rem;
  }

  // ------------------------------------------------------------ レイアウト
  function alignPositions(ver) {
    if (ver === 1) return [];
    const n = Math.floor(ver / 7) + 2, size = ver * 4 + 17;
    const step = Math.floor((ver * 8 + n * 3 + 5) / (n * 4 - 4)) * 2;
    const r = [6];
    for (let i = 0; i < n - 1; i++) r.push(size - 7 - i * step);
    return r.sort((a, b) => a - b);
  }
  function rawDataModules(ver) {
    let r = (16 * ver + 128) * ver + 64;
    if (ver >= 2) {
      const n = Math.floor(ver / 7) + 2;
      r -= (25 * n - 10) * n - 55;
      if (ver >= 7) r -= 36;
    }
    return r;
  }
  function formatBits(ecl, mask) {
    const data = (FMT[ecl] << 3) | mask;
    let rem = data;
    for (let i = 0; i < 10; i++) rem = (rem << 1) ^ ((rem >> 9) * 0x537);
    return ((data << 10) | rem) ^ 0x5412;
  }

  class Layout {
    constructor(ver, ecl) {
      this.ver = ver; this.ecl = ecl;
      const s = (this.size = ver * 4 + 17);
      this.mod = new Uint8Array(s * s);
      this.isf = new Uint8Array(s * s);
      const f = (x, y, v) => { this.mod[y * s + x] = v ? 1 : 0; this.isf[y * s + x] = 1; };
      for (let i = 0; i < s; i++) { f(6, i, i % 2 === 0); f(i, 6, i % 2 === 0); }
      for (const [cx, cy] of [[3, 3], [s - 4, 3], [3, s - 4]]) {
        for (let dy = -4; dy <= 4; dy++) for (let dx = -4; dx <= 4; dx++) {
          const x = cx + dx, y = cy + dy;
          if (x >= 0 && x < s && y >= 0 && y < s) {
            const d = Math.max(Math.abs(dx), Math.abs(dy));
            f(x, y, d !== 2 && d !== 4);
          }
        }
      }
      const ap = alignPositions(ver), n = ap.length;
      for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
        if ((i === 0 && j === 0) || (i === 0 && j === n - 1) || (i === n - 1 && j === 0)) continue;
        for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++)
          f(ap[i] + dx, ap[j] + dy, Math.max(Math.abs(dx), Math.abs(dy)) !== 1);
      }
      this.drawFormat(0, this.mod);
      if (ver >= 7) {
        let rem = ver;
        for (let i = 0; i < 12; i++) rem = (rem << 1) ^ ((rem >> 11) * 0x1f25);
        const bits = (ver << 12) | rem;
        for (let i = 0; i < 18; i++) {
          const b = (bits >> i) & 1, a = s - 11 + (i % 3), c = Math.floor(i / 3);
          f(a, c, b); f(c, a, b);
        }
      }
      // ジグザグ配置
      this.pos = [];
      for (let right = s - 1; right >= 1; right -= 2) {
        if (right === 6) right = 5;
        for (let vert = 0; vert < s; vert++) for (let j = 0; j < 2; j++) {
          const x = right - j, up = ((right + 1) & 2) === 0, y = up ? s - 1 - vert : vert;
          if (!this.isf[y * s + x]) this.pos.push(y * s + x);
        }
      }
      if (this.pos.length !== rawDataModules(ver)) throw new Error('layout bug');
    }
    drawFormat(mask, g) {
      const s = this.size, bits = formatBits(this.ecl, mask), bit = (i) => (bits >> i) & 1;
      const put = (x, y, v) => { g[y * s + x] = v; this.isf[y * s + x] = 1; };
      for (let i = 0; i < 6; i++) put(8, i, bit(i));
      put(8, 7, bit(6)); put(8, 8, bit(7)); put(7, 8, bit(8));
      for (let i = 9; i < 15; i++) put(14 - i, 8, bit(i));
      for (let i = 0; i < 8; i++) put(s - 1 - i, 8, bit(i));
      for (let i = 8; i < 15; i++) put(8, s - 15 + i, bit(i));
      put(8, s - 8, 1);
    }
  }

  // ------------------------------------------------------------ ビット集合
  function lowBit(v) {
    for (let w = 0; w < v.length; w++) {
      const x = v[w];
      if (x) return w * 32 + (31 - Math.clz32(x & -x));
    }
    return -1;
  }
  function xorInto(a, b) { for (let i = 0; i < a.length; i++) a[i] ^= b[i]; }
  function parityAnd(a, b) {
    let p = 0;
    for (let i = 0; i < a.length; i++) {
      let x = a[i] & b[i];
      x ^= x >>> 16; x ^= x >>> 8; x ^= x >>> 4; x ^= x >>> 2; x ^= x >>> 1;
      p ^= x & 1;
    }
    return p;
  }
  function mulberry32(seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6d2b79f5) >>> 0;
      let t = a;
      t = Math.imul(t ^ (t >>> 15), t | 1);
      t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  // ------------------------------------------------------------ 本体
  class ArtQR {
    constructor(bytes, ver, ecl) {
      const L = (this.L = new Layout(ver, ecl));
      this.ver = ver; this.ecl = ecl;
      const rawCw = L.pos.length >> 3, nb = NB[ecl][ver], e = (this.e = ECC[ecl][ver]);
      const shortLen = Math.floor(rawCw / nb), nShort = nb - (rawCw % nb);
      this.k = [];
      for (let b = 0; b < nb; b++) this.k.push(shortLen - e + (b < nShort ? 0 : 1));
      const D = this.k.reduce((a, b) => a + b, 0);
      // 固定プレフィックス: バイトモード + 文字数 + 本文 + 終端子
      const cc = ver <= 9 ? 8 : 16;
      const bits = [0, 1, 0, 0];
      for (let i = cc - 1; i >= 0; i--) bits.push((bytes.length >> i) & 1);
      for (const by of bytes) for (let i = 7; i >= 0; i--) bits.push((by >> i) & 1);
      bits.push(0, 0, 0, 0);
      if (bytes.length >= 1 << cc || bits.length > D * 8)
        throw new RangeError(`データが長すぎ (${bits.length} bit > 容量 ${D * 8} bit)`);
      this.freeBits = D * 8 - bits.length;

      const order = [], maxk = Math.max(...this.k);
      for (let i = 0; i < maxk; i++) for (let b = 0; b < nb; b++) if (i < this.k[b]) order.push([b, i]);
      for (let i = 0; i < e; i++) for (let b = 0; b < nb; b++) order.push([b, this.k[b] + i]);

      const gen = rsGen(e);
      this.blocks = [];
      let g0 = 0;
      for (let b = 0; b < nb; b++) {
        const kb = this.k[b], n = (kb + e) * 8;
        const varOf = new Int32Array(kb * 8).fill(-1);
        let nv = 0;
        const cst = new Uint8Array(n), fixed = new Array(kb).fill(0);
        for (let i = 0; i < kb; i++) for (let j = 0; j < 8; j++) {
          const G = (g0 + i) * 8 + j;
          if (G < bits.length) { cst[i * 8 + j] = bits[G]; fixed[i] |= bits[G] << (7 - j); }
          else varOf[i * 8 + j] = nv++;
        }
        const W = Math.max(1, (nv + 31) >>> 5);
        const vec = new Array(n).fill(null);
        for (let i = 0; i < kb * 8; i++) {
          const v = varOf[i];
          if (v >= 0) { const u = new Uint32Array(W); u[v >>> 5] |= 1 << (v & 31); vec[i] = u; }
        }
        const ce = rsRem(fixed, gen);
        for (let r = 0; r < e; r++) for (let jj = 0; jj < 8; jj++) {
          cst[(kb + r) * 8 + jj] = (ce[r] >> (7 - jj)) & 1;
          vec[(kb + r) * 8 + jj] = new Uint32Array(W);
        }
        // 単位ベクトルのECC: 位置iのビットjだけ1 → 後ろに (kb-1-i) 個の0を流す
        for (let j = 0; j < 8; j++) {
          let st = rsFeed(new Array(e).fill(0), 1 << (7 - j), gen);
          for (let i = kb - 1; i >= 0; i--) {
            const v = varOf[i * 8 + j];
            if (v >= 0) {
              const w = v >>> 5, m = 1 << (v & 31);
              for (let r = 0; r < e; r++) {
                const by = st[r];
                if (by) for (let jj = 0; jj < 8; jj++) if ((by >> (7 - jj)) & 1) vec[(kb + r) * 8 + jj][w] |= m;
              }
            }
            st = rsFeed(st, 0, gen);
          }
        }
        this.blocks.push({ kb, nv, W, vec, cst });
        g0 += kb;
      }
      const s = L.size;
      this.cell = new Int32Array(s * s).fill(-1); // block*65536 + (i*8+j)
      for (let c = 0; c < order.length; c++) {
        const [b, i] = order[c];
        for (let j = 0; j < 8; j++) this.cell[L.pos[c * 8 + j]] = b * 65536 + i * 8 + j;
      }
      this.remainder = L.pos.slice(rawCw * 8);
    }

    /** target: Int8Array(s*s) -1=気にしない/0=白/1=黒, weight: Float32Array(s*s) */
    render(target, weight, mask, budget, rng) {
      const L = this.L, s = L.size, mf = MASKS[mask], B = this.blocks;
      const bases = B.map(() => new Map());
      const cells = [];
      for (let p = 0; p < s * s; p++) if (target[p] >= 0 && this.cell[p] >= 0) cells.push(p);
      cells.sort((a, b) => weight[b] - weight[a]);
      for (const p of cells) {
        const code = this.cell[p], b = code >> 16, idx = code & 65535, blk = B[b];
        if (blk.nv === 0 || bases[b].size === blk.nv) continue;
        const v0 = blk.vec[idx];
        if (!v0) continue;
        const v = v0.slice();
        let r = target[p] ^ (mf(p % s, (p / s) | 0) ? 1 : 0) ^ blk.cst[idx];
        const basis = bases[b];
        for (;;) {
          const lb = lowBit(v);
          if (lb < 0) break;
          const row = basis.get(lb);
          if (row) { xorInto(v, row.v); r ^= row.r; } else { basis.set(lb, { v, r }); break; }
        }
      }
      const sol = B.map((blk, b) => {
        const x = new Uint32Array(blk.W), basis = bases[b];
        for (let v = 0; v < blk.nv; v++) if (!basis.has(v) && rng() < 0.5) x[v >>> 5] |= 1 << (v & 31);
        const piv = [...basis.keys()].sort((a, c) => c - a);
        for (const p of piv) {
          const row = basis.get(p);
          if (row.r ^ parityAnd(row.v, x)) x[p >>> 5] |= 1 << (p & 31);
        }
        return x;
      });
      const grid = L.mod.slice();
      for (let p = 0; p < s * s; p++) {
        const code = this.cell[p];
        if (code < 0) continue;
        const b = code >> 16, idx = code & 65535, blk = B[b], v = blk.vec[idx];
        const bit = (v ? parityAnd(v, sol[b]) : 0) ^ blk.cst[idx];
        grid[p] = bit ^ (mf(p % s, (p / s) | 0) ? 1 : 0);
      }
      for (const p of this.remainder) grid[p] = target[p] >= 0 ? target[p] : rng() < 0.5 ? 1 : 0;
      L.drawFormat(mask, grid);

      // 誤り訂正バジェットで合わなかった符号語を上書き
      const perBlock = new Map();
      for (let p = 0; p < s * s; p++) {
        if (target[p] < 0 || this.cell[p] < 0 || grid[p] === target[p]) continue;
        const code = this.cell[p], b = code >> 16, cw = (code & 65535) >> 3;
        if (!perBlock.has(b)) perBlock.set(b, new Map());
        const m = perBlock.get(b);
        if (!m.has(cw)) m.set(cw, []);
        m.get(cw).push(p);
      }
      const limit = Math.floor(Math.floor(this.e / 2) * budget);
      let forced = 0;
      const wsum = (ps) => ps.reduce((a, p) => a + weight[p], 0);
      for (const m of perBlock.values()) {
        const list = [...m.values()].sort((a, c) => wsum(c) - wsum(a));
        for (const ps of list.slice(0, limit)) { for (const p of ps) grid[p] = target[p]; forced++; }
      }
      let got = 0, tot = 0, miss = 0;
      for (let p = 0; p < s * s; p++) {
        if (target[p] < 0) continue;
        tot += weight[p];
        if (grid[p] === target[p]) got += weight[p]; else miss++;
      }
      const cnt = target.reduce((a, t) => a + (t >= 0 ? 1 : 0), 0);
      return { grid, score: tot ? got / tot : 1, plain: cnt ? 1 - miss / cnt : 1, miss, forced, mask };
    }
  }

  // ------------------------------------------------------------ ターゲット
  /** hi: RGBA(N×N, N=3*size) から目標(1モジュール単位)と優先度を作る */
  function makeTarget(L, hi, opts, rng) {
    const s = L.size, N = s * 3;
    const ink = new Float32Array(s * s);
    for (let y = 0; y < s; y++) for (let x = 0; x < s; x++) {
      let sum = 0;
      for (let j = 0; j < 3; j++) for (let i = 0; i < 3; i++) {
        const o = ((y * 3 + j) * N + x * 3 + i) * 4;
        sum += 0.299 * hi[o] + 0.587 * hi[o + 1] + 0.114 * hi[o + 2];
      }
      ink[y * s + x] = 255 - sum / 9;
    }
    const on = (x, y) => ink[y * s + x] >= opts.threshold;
    const target = new Int8Array(s * s).fill(-1), weight = new Float32Array(s * s);
    const W = opts.weights || { edge: 3, ink: 2, bg: 1 };
    for (let y = 0; y < s; y++) for (let x = 0; x < s; x++) {
      const p = y * s + x;
      if (L.isf[p]) continue;
      const o = on(x, y);
      target[p] = (o ? 1 : 0) ^ (opts.invert ? 1 : 0);
      if (opts.priority === 'random') { weight[p] = rng() + 0.01; continue; }
      if (opts.priority === 'contrast') { // 本家QArt風: 周囲の濃淡のばらつきが大きいところ優先
        let n = 0, sm = 0, sq = 0;
        for (let dy = -3; dy <= 3; dy++) for (let dx = -3; dx <= 3; dx++) {
          const xx = x + dx, yy = y + dy;
          if (xx < 0 || yy < 0 || xx >= s || yy >= s) continue;
          const v = ink[yy * s + xx]; n++; sm += v; sq += v * v;
        }
        weight[p] = sq / n - (sm / n) ** 2 + rng() * 10;
        continue;
      }
      let edge = false;
      for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
        const xx = x + dx, yy = y + dy;
        if (xx >= 0 && yy >= 0 && xx < s && yy < s && on(xx, yy) !== o) edge = true;
      }
      const conf = Math.abs(ink[p] - 128) / 128;
      weight[p] = (edge ? W.edge : o ? W.ink : W.bg) * (0.5 + 0.5 * conf) + rng() * 0.05;
    }
    // 優先エリア（なぞった場所）: 重みを (1 + 強さ×塗った濃さ) 倍にする
    if (opts.boost) for (let p = 0; p < s * s; p++) if (target[p] >= 0) weight[p] *= opts.boost[p];
    return { target, weight };
  }

  // ------------------------------------------------------------ 描画
  const lum = (r, g, b) => 0.299 * r + 0.587 * g + 0.114 * b;
  /**
   * style: 'plain' | 'bw' | 'color'
   * opts: { scale, quiet, center, margin, darkMax, lightMin, invert, threshold, fg, bg }
   */
  function renderImage(grid, L, hi, style, opts) {
    const s = L.size, sc = opts.scale, q = opts.quiet, n = (s + 2 * q) * sc, N = s * 3;
    const data = new Uint8ClampedArray(n * n * 4);
    const fg = opts.fg || [0, 0, 0], bg = opts.bg || [255, 255, 255];
    for (let i = 0; i < n * n; i++) { data[i * 4] = bg[0]; data[i * 4 + 1] = bg[1]; data[i * 4 + 2] = bg[2]; data[i * 4 + 3] = 255; }
    const put = (X, Y, c) => { const o = (Y * n + X) * 4; data[o] = c[0]; data[o + 1] = c[1]; data[o + 2] = c[2]; };
    const sub = sc / 3, cMin = Math.max(1, Math.round(sc * opts.center));
    const BLACK = fg, WHITE = bg;
    const adjust = (c, wantDark) => {
      const y = lum(c[0], c[1], c[2]);
      if (wantDark && y > opts.darkMax) { const k = opts.darkMax / y; return [c[0] * k, c[1] * k, c[2] * k]; }
      if (!wantDark && y < opts.lightMin) { const k = (255 - opts.lightMin) / (255 - y); return c.map((v) => 255 - (255 - v) * k); }
      return c;
    };
    const cell = new Array(sc * sc);
    const src = opts.hiFull || hi;
    // 真ん中の点用: 黒マスは明るさ centerDark 以下、白マスは centerLight 以上に（色味は残す）
    const strict = (c, wantDark) => {
      const y = lum(c[0], c[1], c[2]), cd = opts.centerDark ?? 35, cl = opts.centerLight ?? 225;
      if (wantDark && y > cd) { const k = cd / Math.max(y, 1e-3); return [c[0] * k, c[1] * k, c[2] * k]; }
      if (!wantDark && y < cl) { const k = (255 - cl) / Math.max(255 - y, 1e-3); return c.map((v) => 255 - (255 - v) * k); }
      return c;
    };
    // 消した位置合わせパターンを周りになじませる: 絵の明暗を仮の値にして、
    // 周りのデータマスと同じくらいの割合でザラザラ（絵と逆のマス）を混ぜる
    let isFn = L.isf;
    if (opts.erased && opts.erasedLook !== 'raw') {
      grid = grid.slice(); isFn = L.isf.slice();
      const want = (x, y) => {
        let ink = 0;
        for (let j = 0; j < 3; j++) for (let i = 0; i < 3; i++) {
          const o = ((y * 3 + j) * N + x * 3 + i) * 4;
          ink += 255 - lum(hi[o], hi[o + 1], hi[o + 2]);
        }
        return ((ink / 9 >= opts.threshold) !== !!opts.invert) ? 1 : 0;
      };
      const rand = mulberry32(12345);
      for (let p = 0; p < s * s; p++) {
        if (!opts.erased[p]) continue;
        const x = p % s, y = (p / s) | 0;
        let n = 0, bad = 0;
        for (let dy = -5; dy <= 5; dy++) for (let dx = -5; dx <= 5; dx++) {
          const xx = x + dx, yy = y + dy, q2 = yy * s + xx;
          if (xx < 0 || yy < 0 || xx >= s || yy >= s || L.isf[q2] || opts.erased[q2]) continue;
          n++; if (grid[q2] !== want(xx, yy)) bad++;
        }
        const v = want(x, y);
        grid[p] = n && rand() < bad / n ? 1 - v : v;
        isFn[p] = 0;
      }
    }
    for (let y = 0; y < s; y++) for (let x = 0; x < s; x++) {
      const p = y * s + x, X0 = (x + q) * sc, Y0 = (y + q) * sc, want = grid[p] === 1;
      if (opts.erased && opts.erased[p] && opts.erasedLook === 'raw') { // 消した位置合わせパターン: 絵をそのまま描く
        const sub3 = [];
        let inkSum = 0;
        for (let j = 0; j < 3; j++) for (let i = 0; i < 3; i++) {
          const o = ((y * 3 + j) * N + x * 3 + i) * 4, c = [hi[o], hi[o + 1], hi[o + 2]];
          const dark = (255 - lum(c[0], c[1], c[2]) >= opts.threshold) !== !!opts.invert;
          inkSum += 255 - lum(c[0], c[1], c[2]);
          sub3.push(style === 'color' ? c : dark ? BLACK : WHITE);
        }
        const plainDark = (inkSum / 9 >= opts.threshold) !== !!opts.invert;
        const F2 = opts.hiFull ? s * sc : 0;
        for (let dy = 0; dy < sc; dy++) for (let dx = 0; dx < sc; dx++) {
          let col = sub3[Math.min(2, (dy / sub) | 0) * 3 + Math.min(2, (dx / sub) | 0)];
          if (F2 && style === 'color') { const o = ((y * sc + dy) * F2 + x * sc + dx) * 4; col = [opts.hiFull[o], opts.hiFull[o + 1], opts.hiFull[o + 2]]; }
          put(X0 + dx, Y0 + dy, style === 'plain' ? (plainDark ? BLACK : WHITE) : col);
        }
        continue;
      }
      if (style === 'plain' || isFn[p]) {
        const c = want ? BLACK : WHITE;
        for (let dy = 0; dy < sc; dy++) for (let dx = 0; dx < sc; dx++) put(X0 + dx, Y0 + dy, c);
        continue;
      }
      // まわりの色: hiFull（出力と同じ解像度の絵）があればピクセルごと、なければ 3×3 のサブセル
      const F = opts.hiFull ? s * sc : 0;
      const pix = (dx, dy) => {
        let o;
        if (F) o = ((y * sc + dy) * F + x * sc + dx) * 4;
        else o = ((y * 3 + Math.min(2, (dy / sub) | 0)) * N + x * 3 + Math.min(2, (dx / sub) | 0)) * 4;
        return [src[o], src[o + 1], src[o + 2]];
      };
      const center = new Array(sc * sc);
      for (let dy = 0; dy < sc; dy++) for (let dx = 0; dx < sc; dx++) {
        const c0 = pix(dx, dy), i = dy * sc + dx;
        if (style === 'bw') {
          const dark = (255 - lum(c0[0], c0[1], c0[2]) >= opts.threshold) !== !!opts.invert;
          cell[i] = dark ? BLACK : WHITE;
          center[i] = want ? BLACK : WHITE;
        } else {
          cell[i] = adjust(c0, want);
          // 真ん中の点: 絵の色を残しつつ、明るさだけもっと強く寄せる（tint）か、白黒にする
          center[i] = opts.centerTint ? strict(c0, want) : want ? BLACK : WHITE;
        }
      }
      // 平均の暗さが 0.5±margin を超えるまで中心を広げる（ボケても読めるように）
      let c = cMin, c0;
      for (;;) {
        c0 = ((sc - c) / 2) | 0;
        let dark = 0;
        for (let dy = 0; dy < sc; dy++) for (let dx = 0; dx < sc; dx++) {
          const inC = dx >= c0 && dx < c0 + c && dy >= c0 && dy < c0 + c;
          const col = inC ? center[dy * sc + dx] : cell[dy * sc + dx];
          dark += 1 - lum(col[0], col[1], col[2]) / 255;
        }
        dark /= sc * sc;
        if ((want ? dark >= 0.5 + opts.margin : dark <= 0.5 - opts.margin) || c >= sc) break;
        c++;
      }
      for (let dy = 0; dy < sc; dy++) for (let dx = 0; dx < sc; dx++) {
        const inC = dx >= c0 && dx < c0 + c && dy >= c0 && dy < c0 + c;
        put(X0 + dx, Y0 + dy, inC ? center[dy * sc + dx] : cell[dy * sc + dx]);
      }
    }
    return { width: n, height: n, data };
  }

  // ------------------------------------------------------------ 読み取りテスト
  function toGray(img) {
    const g = new Uint8ClampedArray(img.width * img.height);
    for (let i = 0; i < g.length; i++) g[i] = lum(img.data[i * 4], img.data[i * 4 + 1], img.data[i * 4 + 2]);
    return { width: img.width, height: img.height, g };
  }
  function resizeGray(src, nw, nh) {
    const { width: w, height: h, g } = src, out = new Uint8ClampedArray(nw * nh);
    for (let y = 0; y < nh; y++) {
      const y0 = Math.floor((y * h) / nh), y1 = Math.max(y0 + 1, Math.floor(((y + 1) * h) / nh));
      for (let x = 0; x < nw; x++) {
        const x0 = Math.floor((x * w) / nw), x1 = Math.max(x0 + 1, Math.floor(((x + 1) * w) / nw));
        let sum = 0;
        for (let yy = y0; yy < y1; yy++) for (let xx = x0; xx < x1; xx++) sum += g[yy * w + xx];
        out[y * nw + x] = sum / ((y1 - y0) * (x1 - x0));
      }
    }
    return { width: nw, height: nh, g: out };
  }
  function boxBlur(src, r) {
    const { width: w, height: h } = src;
    let a = Float32Array.from(src.g), b = new Float32Array(w * h);
    for (let pass = 0; pass < 3; pass++) {
      for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
        let s = 0, n = 0;
        for (let d = -r; d <= r; d++) { const xx = x + d; if (xx >= 0 && xx < w) { s += a[y * w + xx]; n++; } }
        b[y * w + x] = s / n;
      }
      for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
        let s = 0, n = 0;
        for (let d = -r; d <= r; d++) { const yy = y + d; if (yy >= 0 && yy < h) { s += b[yy * w + x]; n++; } }
        a[y * w + x] = s / n;
      }
    }
    return { width: w, height: h, g: Uint8ClampedArray.from(a) };
  }
  function grayToRGBA(src) {
    const d = new Uint8ClampedArray(src.width * src.height * 4);
    for (let i = 0; i < src.g.length; i++) { d[i * 4] = d[i * 4 + 1] = d[i * 4 + 2] = src.g[i]; d[i * 4 + 3] = 255; }
    return d;
  }
  /** decode(rgba, w, h) → 文字列 or null。戻り値: {ok, passed:[], failed:[]} */
  function robustCheck(img, modulePx, modules, decode, expected, full) {
    const g = toGray(img);
    const tests = [];
    const at = (px) => resizeGray(g, Math.round((img.width * px) / modulePx), Math.round((img.height * px) / modulePx));
    tests.push(['4px', () => at(4)]);
    if (full) {
      tests.push(['3px', () => at(3)]);
      tests.push(['ボケ', () => resizeGray(boxBlur(at(6), 1), Math.round((img.width * 4) / modulePx), Math.round((img.height * 4) / modulePx))]);
      tests.push(['低コントラスト', () => { const t = at(4); t.g = t.g.map((v) => 70 + v * 0.45); return t; }]);
    }
    const passed = [], failed = [];
    for (const [name, mk] of tests) {
      const t = mk();
      let txt = null;
      try { txt = decode(grayToRGBA(t), t.width, t.height); } catch (e) { txt = null; }
      (txt === expected ? passed : failed).push(name);
      if (txt !== expected) break; // 1つでも落ちたら打ち切り
    }
    return { ok: failed.length === 0, passed, failed };
  }

  // ------------------------------------------------------------ 調整スライダー
  /** 1=読み取り最優先 … 5=見た目最優先 */
  const BALANCE = {
    1: { vStart: 4, center: 0.55, margin: 0.3, budget: 0, budgetPlain: 0.2, presetStart: 1 },
    2: { vStart: 4, center: 0.5, margin: 0.28, budget: 0, budgetPlain: 0.35, presetStart: 0 },
    3: { vStart: 5, center: 0.45, margin: 0.25, budget: 0, budgetPlain: 0.5, presetStart: 0 },
    4: { vStart: 6, center: 0.4, margin: 0.2, budget: 0.25, budgetPlain: 0.6, presetStart: 0 },
    5: { vStart: 8, center: 0.34, margin: 0.15, budget: 0.5, budgetPlain: 0.75, presetStart: 0 },
  };
  // カラーの明るさ制限: 見た目重視 → 読み取り重視
  const COLOR_PRESETS = [[95, 175], [60, 210], [40, 225], [30, 230], [0, 255]];

  function chooseVersion(bytes, ecl, vStart, ratio) {
    for (let v = Math.max(1, vStart); v <= 40; v++) {
      let q;
      try { q = new ArtQR(bytes, v, ecl); } catch (e) { continue; }
      if (q.freeBits >= ratio * q.L.pos.length) return q;
    }
    for (let v = 40; v >= 1; v--) { try { return new ArtQR(bytes, v, ecl); } catch (e) { /* */ } }
    throw new RangeError('データが長すぎてQRに入らない');
  }

  const sleep = () => new Promise((r) => setTimeout(r, 0));

  // n×n の RGBA を時計回りに 90°×k 回す
  function rotateRGBA(data, n, k) {
    k = ((k % 4) + 4) % 4;
    if (!k) return data;
    const out = new Uint8ClampedArray(data.length);
    for (let y = 0; y < n; y++) for (let x = 0; x < n; x++) {
      let X = x, Y = y;
      for (let i = 0; i < k; i++) { const t = X; X = n - 1 - Y; Y = t; }
      const o = (y * n + x) * 4, d = (Y * n + X) * 4;
      out[d] = data[o]; out[d + 1] = data[o + 1]; out[d + 2] = data[o + 2]; out[d + 3] = data[o + 3];
    }
    return out;
  }
  // 空ける角 → QRを時計回りに何回まわすか（ふつうのQRは右下が空いてる）
  const OPEN_CORNER = { br: 0, bl: 1, tl: 2, tr: 3 };

  /**
   * opts:
   *  data(string), makeHi(N)→RGBA(N×N), style('color'|'bw'|'plain'), balance(1-5),
   *  version(null=自動), ecl, mask(null=自動), budget/center/margin(null=スライダーに従う),
   *  darkMax/lightMin(null=自動), invert, threshold, priority, scale, quiet, seed,
   *  robust('full'|'basic'|'off'), decode(rgba,w,h), fg, bg, log(msg)
   */
  async function generate(opts) {
    const log = opts.log || (() => {});
    // 途中で新しい生成が始まったら止める（リアルタイム更新用）
    const tick = async () => {
      await sleep();
      if (opts.cancelled && opts.cancelled()) { const e = new Error('cancelled'); e.cancelled = true; throw e; }
    };
    const bytes = new TextEncoder().encode(opts.data);
    const bal = BALANCE[opts.balance || 3];
    const ecl = opts.ecl || 'L';
    const halftone = opts.style !== 'plain';
    const q = opts.version
      ? new ArtQR(bytes, opts.version, ecl)
      : chooseVersion(bytes, ecl, halftone ? bal.vStart : Math.max(bal.vStart, 6), 0.5);
    const s = q.L.size;
    log(`version ${q.ver}-${ecl}（${s}×${s}マス）自由ビット ${q.freeBits}`);
    await tick();
    // 空ける角を変えるときは、QRを回す代わりに「絵を逆に回して」作って、最後に出来上がりを回す
    const rot = OPEN_CORNER[opts.openCorner || 'br'] || 0;
    const hi = rotateRGBA(opts.makeHi(s * 3, s), s * 3, 4 - rot);
    const scale = opts.scale || 12;
    // 出力と同じ解像度の絵（まわりのマスをピクセル単位で描く用）
    const hiFull = opts.style !== 'plain' && opts.fullRes !== false ? rotateRGBA(opts.makeHi(s * scale, s), s * scale, 4 - rot) : null;
    const toView = (u, v) => { for (let i = 0; i < rot; i++) { const t = u; u = 1 - v; v = t; } return [u, v]; };
    const rng = mulberry32(opts.seed || 1);
    const tOpts = { threshold: opts.threshold ?? 128, invert: opts.style === 'color' ? false : !!opts.invert, priority: opts.priority || 'edge' };
    // priorityMap(u, v) → 0〜1（QRの範囲を 0〜1 にした座標で、なぞった濃さ）
    let boosted = null;
    if (opts.priorityMap) {
      const k = opts.priorityStrength ?? 10;
      tOpts.boost = new Float32Array(s * s).fill(1);
      boosted = new Uint8Array(s * s);
      for (let y = 0; y < s; y++) for (let x = 0; x < s; x++) {
        const v = opts.priorityMap(...toView((x + 0.5) / s, (y + 0.5) / s));
        if (v > 0.05) { tOpts.boost[y * s + x] = 1 + k * v; boosted[y * s + x] = 1; }
      }
    }
    const { target, weight } = makeTarget(q.L, hi, tOpts, rng);
    const budget = opts.budget ?? (halftone ? bal.budget : bal.budgetPlain);
    const masks = opts.mask == null ? [0, 1, 2, 3, 4, 5, 6, 7] : [opts.mask];
    const results = [];
    for (const m of masks) {
      results.push(q.render(target, weight, m, budget, mulberry32((opts.seed || 1) + m * 7919)));
      log(`マスク ${m}: 一致率 ${(results[results.length - 1].score * 100).toFixed(1)}%`);
      await tick();
    }
    results.sort((a, b) => b.score - a.score);
    // なぞった場所だけの一致率
    const prioScore = (grid) => {
      if (!boosted) return null;
      let n = 0, ok = 0;
      for (let p = 0; p < s * s; p++) if (boosted[p] && target[p] >= 0) { n++; if (grid[p] === target[p]) ok++; }
      return n ? ok / n : null;
    };
    const center = opts.center ?? bal.center, margin = opts.margin ?? bal.margin;
    const presets = opts.style === 'color'
      ? (opts.darkMax != null ? [[opts.darkMax, opts.lightMin]] : COLOR_PRESETS.slice(bal.presetStart))
      : [[95, 175]];
    // 小さい四角（位置合わせパターン）を消す: 'center'=外周以外 / 'keepBR'=右下寄りの1個以外 / 'all'
    const erased = new Uint8Array(s * s);
    let erasedCount = 0;
    if (opts.eraseAlign && opts.eraseAlign !== 'none') {
      const ap = alignPositions(q.ver), n = ap.length;
      for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) {
        if ((i === 0 && j === 0) || (i === 0 && j === n - 1) || (i === n - 1 && j === 0)) continue; // ファインダーの場所
        const edge = i === 0 || j === 0 || i === n - 1 || j === n - 1, br = i === n - 1 && j === n - 1;
        const go = opts.eraseAlign === 'all' || (opts.eraseAlign === 'keepBR' && !br) || (opts.eraseAlign === 'center' && !edge);
        if (!go) continue;
        erasedCount++;
        for (let dy = -2; dy <= 2; dy++) for (let dx = -2; dx <= 2; dx++) erased[(ap[j] + dy) * s + ap[i] + dx] = 1;
      }
    }
    const rOpts = { hiFull, centerTint: opts.centerTint ?? true, scale, quiet: opts.quiet ?? 4, center, margin, invert: !!opts.invert, threshold: tOpts.threshold, fg: opts.fg, bg: opts.bg, erased: erasedCount ? erased : null, erasedLook: opts.erasedLook || 'blend' };
    let fallback = null;
    for (const r of results) {
      for (const [dm, lm] of presets) {
        const img = renderImage(r.grid, q.L, hi, opts.style, { ...rOpts, darkMax: dm, lightMin: lm });
        img.data = rotateRGBA(img.data, img.width, rot);
        const info = { version: q.ver, ecl, size: s, mask: r.mask, score: r.score, plain: r.plain, miss: r.miss, forced: r.forced, darkMax: dm, lightMin: lm, budget, center, margin, prioScore: prioScore(r.grid), erasedAlign: erasedCount };
        if (!fallback) fallback = { img, info, check: null };
        if (!opts.decode || opts.robust === 'off') return { img, info, check: null };
        const check = robustCheck(img, rOpts.scale, s, opts.decode, opts.data, opts.robust !== 'basic');
        log(`マスク ${r.mask}${opts.style === 'color' ? ` 明るさ ${dm}/${lm}` : ''}: 読み取りテスト ${check.ok ? 'OK' : 'NG（' + check.failed.join(',') + '）'}`);
        await tick();
        if (check.ok) return { img, info, check };
      }
    }
    fallback.check = { ok: false, passed: [], failed: ['全候補'] };
    return fallback;
  }

  const api = { OPEN_CORNER, rotateRGBA, ArtQR, Layout, makeTarget, renderImage, robustCheck, generate, chooseVersion, mulberry32, BALANCE, COLOR_PRESETS };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  else root.QRArt = api;
})(typeof self !== 'undefined' ? self : this);
