import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// Nonogram solver: exact line DP + constraint propagation + probing + DFS.
// Deterministic: search budgets count line solves, never the clock.

const UNKNOWN = -1, EMPTY = 0, FILLED = 1;

function parseClue(line) {
  const t = line.trim();
  if (t === '' || t === '0') return [];
  return t.split(/\s+/).map(Number).filter((v) => v > 0);
}

function parsePuzzle(text) {
  const lines = text.split('\n');
  const first = (lines[0] || '').trim().split(/\s+/).map(Number);
  const width = first[0], height = first[1];
  const rows = [], cols = [];
  for (let i = 0; i < height; i++) rows.push(parseClue(lines[1 + i] ?? '0'));
  for (let i = 0; i < width; i++) cols.push(parseClue(lines[1 + height + i] ?? '0'));
  return { width, height, rows, cols };
}

// One line's DP works over (pos, b): pos cells handled, b blocks placed, pos at a gap
// (the separator after block b-1 is already consumed). Steps: place one EMPTY cell, or
// place block b whole plus its trailing separator. Forward table F and backward table G
// together mark every cell that is FILLED in all completions and every cell EMPTY in all.
function buildLine(clue, n) {
  const k = clue.length;
  const pref = [0];
  for (let b = 0; b < k; b++) pref.push(pref[b] + clue[b]);
  const total = pref[k];
  // Gap state (pos, b) is only reachable for b in [bLo[pos], bHi[pos]].
  const bLo = new Int16Array(n + 1), bHi = new Int16Array(n + 1);
  const minPos = [], maxPos = [];
  for (let b = 0; b <= k; b++) {
    minPos.push(b === 0 ? 0 : b === k ? total + k - 1 : pref[b] + b);
    const rem = total - pref[b];
    maxPos.push(n - (rem + Math.max(0, k - b - 1)));
  }
  for (let pos = 0; pos <= n; pos++) {
    let lo = 0; while (lo < k && maxPos[lo] < pos) lo++;
    let hi = k; while (hi > 0 && minPos[hi] > pos) hi--;
    bLo[pos] = lo; bHi[pos] = hi;
  }
  const sLo = [], sHi = [];
  for (let b = 0; b < k; b++) {
    sLo.push(pref[b] + b);
    sHi.push(n - ((total - pref[b]) + (k - b - 1)));
  }
  return { clue, n, k, bLo, bHi, sLo, sHi };
}

// Deterministic seeded RNG (mulberry32) for restart ordering and local search.
function mulberry(seed) {
  let s = seed >>> 0;
  return () => { s = (s + 0x6D2B79F5) >>> 0; let t = s; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
}

class Solver {
  constructor(puzzle) {
    this.W = puzzle.width; this.H = puzzle.height;
    this.rowLines = puzzle.rows.map((c) => buildLine(c, this.W));
    this.colLines = puzzle.cols.map((c) => buildLine(c, this.H));
    this.work = 0;
    this.budget = 0;
    this.searchSeed = 0;
    this.nodeLimit = 0;
    this.rng = mulberry(1);
    this.maxN = Math.max(this.W, this.H);
    let maxK = 0;
    for (const L of [...this.rowLines, ...this.colLines]) maxK = Math.max(maxK, L.k);
    const dpSize = (this.maxN + 1) * (maxK + 1);
    this.F = new Uint8Array(dpSize);
    this.G = new Uint8Array(dpSize);
    this.CF = new Float64Array(dpSize);
    this.CB = new Float64Array(dpSize);
    this.filledCount = new Float64Array(this.maxN);
    this.pref = new Int16Array(this.maxN + 1);
    this.canF = new Uint8Array(this.maxN);
    this.canE = new Uint8Array(this.maxN);
    this.MF = new Int16Array(dpSize);
    this.MB = new Int16Array(dpSize);
    this.fixedLine = new Uint8Array(this.maxN);
    this.F0 = new Int16Array(this.maxN);
    this.F1 = new Int16Array(this.maxN);
    this.prefFE = new Int16Array(this.maxN + 1);
    this.prefAE = new Int16Array(this.maxN + 1);
    this.tmpDelta = new Int16Array(this.maxN);
    this.propQ = new Int16Array(this.H + this.W + this.W * this.H + 16);
    this.propInQ = new Uint8Array(this.H + this.W);
    this.rowPbuf = Array.from({ length: this.H }, () => new Float64Array(this.W));
    this.colPbuf = Array.from({ length: this.W }, () => new Float64Array(this.H));
    this.scratch1 = new Int8Array(this.W * this.H);
    this.scratch2 = new Int8Array(this.W * this.H);
    this.compParent = new Int32Array(this.W * this.H);
    this.beliefsBuf = new Float64Array(this.W * this.H);
    this.bwTab = new Float64Array(dpSize);
    this.prefLog = new Float64Array(this.maxN + 1);
    this.wEmptyBuf = new Float64Array(this.maxN);
    this.invPp = new Float64Array(this.maxN + 1);
    this.placeCost = new Int16Array(dpSize);
    this.lineCells = new Int8Array(this.maxN);
    this.lineForced = new Int8Array(this.maxN);
    this.diffI = new Int16Array(this.maxN + 1);
    this.diffW = new Float64Array(this.maxN + 1);
    this.evAdd = Array.from({ length: this.maxN + 1 }, () => []);
    this.evDel = Array.from({ length: this.maxN + 1 }, () => []);
    this.candFreq = new Int16Array(1000);
  }
  lg(...a) {}

  // Exact line solve. cells[0..n) in this.lineCells. Fills this.lineForced.
  // Returns false on contradiction.
  lineSolve(L) {
    this.work++;
    const n = L.n, k = L.k, clue = L.clue, st = k + 1;
    const F = this.F, G = this.G, cells = this.lineCells, pref = this.pref;
    pref[0] = 0;
    for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (cells[i] === EMPTY ? 1 : 0);
    F.fill(0, 0, (n + 1) * st); G.fill(0, 0, (n + 1) * st);
    F[0] = 1;
    for (let pos = 0; pos <= n; pos++) {
      const base = pos * st;
      for (let b = L.bLo[pos]; b <= L.bHi[pos]; b++) {
        if (!F[base + b]) continue;
        if (pos < n && cells[pos] !== FILLED) F[(pos + 1) * st + b] = 1;
        if (b < k) {
          const len = clue[b];
          if (pos + len <= n && pref[pos + len] - pref[pos] === 0) {
            if (pos + len === n) F[n * st + b + 1] = 1;
            else if (cells[pos + len] !== FILLED) F[(pos + len + 1) * st + b + 1] = 1;
          }
        }
      }
    }
    if (!F[n * st + k]) return false;
    G[n * st + k] = 1;
    for (let pos = n - 1; pos >= 0; pos--) {
      const base = pos * st;
      for (let b = L.bLo[pos]; b <= L.bHi[pos]; b++) {
        let ok = 0;
        if (cells[pos] !== FILLED && G[(pos + 1) * st + b]) ok = 1;
        else if (b < k) {
          const len = clue[b];
          if (pos + len <= n && pref[pos + len] - pref[pos] === 0) {
            if (pos + len === n) { if (b + 1 === k) ok = 1; }
            else if (cells[pos + len] !== FILLED && G[(pos + len + 1) * st + b + 1]) ok = 1;
          }
        }
        G[base + b] = ok;
      }
    }
    const canF = this.canF; canF.fill(0, 0, n);
    const canE = this.canE; canE.fill(0, 0, n);
    const diffF = this.diffI; diffF.fill(0, 0, n + 1);
    for (let b = 0; b < k; b++) {
      const len = clue[b];
      for (let s = L.sLo[b]; s <= L.sHi[b]; s++) {
        if (!F[s * st + b] || pref[s + len] - pref[s] !== 0) continue;
        const leads = s + len === n ? b + 1 === k : cells[s + len] !== FILLED && G[(s + len + 1) * st + b + 1];
        if (leads) {
          diffF[s]++; diffF[s + len]--;
          if (s + len < n) canE[s + len] = 1; // the separator cell after this block
        }
      }
    }
    { let run = 0; for (let i = 0; i < n; i++) { run += diffF[i]; if (run > 0) canF[i] = 1; } }
    const forced = this.lineForced;
    for (let pos = 0; pos < n; pos++) {
      const c = cells[pos];
      if (c !== UNKNOWN) { forced[pos] = c; continue; }
      let can0 = canE[pos] === 1;
      if (!can0) for (let b = L.bLo[pos]; b <= L.bHi[pos]; b++) if (F[pos * st + b] && G[(pos + 1) * st + b]) { can0 = true; break; }
      const can1 = canF[pos] === 1;
      forced[pos] = can0 && can1 ? UNKNOWN : can1 ? FILLED : EMPTY;
    }
    return true;
  }

  // Count completions of a line (capped). cells in this.lineCells. 0 = contradiction.
  lineCount(L, cap) {
    this.work++;
    const n = L.n, k = L.k, clue = L.clue, st = k + 1;
    const CF = this.CF, cells = this.lineCells, pref = this.pref;
    pref[0] = 0;
    for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (cells[i] === EMPTY ? 1 : 0);
    CF.fill(0, 0, (n + 1) * st); CF[0] = 1;
    for (let pos = 0; pos <= n; pos++) {
      const base = pos * st;
      for (let b = L.bLo[pos]; b <= L.bHi[pos]; b++) {
        const v = CF[base + b]; if (!v) continue;
        if (pos < n && cells[pos] !== FILLED) { const t = (pos + 1) * st + b; CF[t] = Math.min(cap, CF[t] + v); }
        if (b < k) {
          const len = clue[b];
          if (pos + len <= n && pref[pos + len] - pref[pos] === 0) {
            if (pos + len === n) { const t = n * st + b + 1; CF[t] = Math.min(cap, CF[t] + v); }
            else if (cells[pos + len] !== FILLED) { const t = (pos + len + 1) * st + b + 1; CF[t] = Math.min(cap, CF[t] + v); }
          }
        }
      }
    }
    return CF[n * st + k];
  }

  // Completion count (float, uncapped) and per-cell filled probability for a line.
  // outProbs[0..n) receives P(cell filled) over all completions. Returns total count.
  lineProb(L, outProbs) {
    this.work++;
    const n = L.n, k = L.k, clue = L.clue, st = k + 1;
    const CF = this.CF, CB = this.CB, cells = this.lineCells, pref = this.pref;
    pref[0] = 0;
    for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (cells[i] === EMPTY ? 1 : 0);
    CF.fill(0, 0, (n + 1) * st); CF[0] = 1;
    for (let pos = 0; pos <= n; pos++) {
      const base = pos * st;
      for (let b = L.bLo[pos]; b <= L.bHi[pos]; b++) {
        const v = CF[base + b]; if (!v) continue;
        if (pos < n && cells[pos] !== FILLED) CF[(pos + 1) * st + b] += v;
        if (b < k) {
          const len = clue[b];
          if (pos + len <= n && pref[pos + len] - pref[pos] === 0) {
            if (pos + len === n) CF[n * st + b + 1] += v;
            else if (cells[pos + len] !== FILLED) CF[(pos + len + 1) * st + b + 1] += v;
          }
        }
      }
    }
    const total = CF[n * st + k];
    if (total === 0) { outProbs.fill(0, 0, n); return 0; }
    CB.fill(0, 0, (n + 1) * st); CB[n * st + k] = 1;
    for (let pos = n - 1; pos >= 0; pos--) {
      const base = pos * st;
      for (let b = L.bLo[pos]; b <= L.bHi[pos]; b++) {
        let v = 0;
        if (cells[pos] !== FILLED) v += CB[(pos + 1) * st + b];
        if (b < k) {
          const len = clue[b];
          if (pos + len <= n && pref[pos + len] - pref[pos] === 0) {
            if (pos + len === n) { if (b + 1 === k) v += 1; }
            else if (cells[pos + len] !== FILLED) v += CB[(pos + len + 1) * st + b + 1];
          }
        }
        CB[base + b] = v;
      }
    }
    const fc = this.filledCount; fc.fill(0, 0, n);
    const diffW = this.diffW; diffW.fill(0, 0, n + 1);
    for (let b = 0; b < k; b++) {
      const len = clue[b];
      for (let s = L.sLo[b]; s <= L.sHi[b]; s++) {
        const pre = CF[s * st + b]; if (!pre || pref[s + len] - pref[s] !== 0) continue;
        let suf = 0;
        if (s + len === n) suf = b + 1 === k ? 1 : 0;
        else if (cells[s + len] !== FILLED) suf = CB[(s + len + 1) * st + b + 1];
        if (suf) { const w = pre * suf; for (let i = s; i < s + len; i++) fc[i] += w; }
      }
    }

    for (let i = 0; i < n; i++) outProbs[i] = cells[i] === FILLED ? 1 : cells[i] === EMPTY ? 0 : fc[i] / total;
    return total;
  }

  // Weighted line marginals for belief propagation. w1[i] = incoming belief that cell i
  // is filled (from the perpendicular factor). outMarg[i] = marginal P(cell i filled)
  // over this line's completions weighted by the incoming beliefs. False on contradiction.
  lineWeighted(L, w1, outMarg) {
    this.work++;
    const n = L.n, k = L.k, clue = L.clue, st = k + 1;
    const F = this.CF, B = this.CB, cells = this.lineCells, pref = this.pref;
    pref[0] = 0;
    for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (cells[i] === EMPTY ? 1 : 0);
    const wE = this.wEmptyBuf;
    for (let i = 0; i < n; i++) wE[i] = cells[i] === EMPTY ? 1 : 1 - w1[i];
    // Block weights via prefix products. Incoming weights are clamped to >=1e-4 by
    // the caller, so products over <=70 cells stay above 1e-280 (no underflow).
    // Known-empty cells use factor 1 here; placements spanning them are excluded
    // by the pref check before their weight is ever read.
    const pp = this.prefLog; pp[0] = 1;
    for (let i = 0; i < n; i++) pp[i + 1] = pp[i] * (cells[i] === EMPTY ? 1 : w1[i]);
    const invPp = this.invPp;
    for (let i = 0; i <= n; i++) invPp[i] = 1 / pp[i];
    const bwTab = this.bwTab;
    for (let b = 0; b < k; b++) {
      const len = clue[b];
      for (let s = L.sLo[b]; s <= L.sHi[b]; s++) {
        // Negative marks an invalid placement (known-empty span or filled separator).
        bwTab[s * st + b] = (pref[s + len] - pref[s] === 0 && (s + len === n || cells[s + len] !== FILLED)) ? pp[s + len] * invPp[s] : -1;
      }
    }
    const blockW = (s, len, b) => bwTab[s * st + b];
    F.fill(0, 0, (n + 1) * st); F[0] = 1;
    for (let pos = 0; pos <= n; pos++) {
      const base = pos * st;
      const canE = pos < n && cells[pos] !== FILLED;
      for (let b = L.bLo[pos]; b <= L.bHi[pos]; b++) {
        const v = F[base + b]; if (!v) continue;
        if (canE) F[(pos + 1) * st + b] += v * wE[pos];
        if (b < k) {
          const bw = bwTab[base + b];
          if (bw >= 0) {
            const len = clue[b];
            if (pos + len === n) F[n * st + b + 1] += v * bw;
            else F[(pos + len + 1) * st + b + 1] += v * bw * wE[pos + len];
          }
        }
      }
    }
    const total = F[n * st + k];
    if (!(total > 0)) return false;
    B.fill(0, 0, (n + 1) * st); B[n * st + k] = 1;
    for (let pos = n - 1; pos >= 0; pos--) {
      const base = pos * st;
      const canE = cells[pos] !== FILLED;
      for (let b = L.bLo[pos]; b <= L.bHi[pos]; b++) {
        let v = 0;
        if (canE) v += wE[pos] * B[(pos + 1) * st + b];
        if (b < k) {
          const bw = bwTab[base + b];
          if (bw >= 0) {
            const len = clue[b];
            if (pos + len === n) v += bw * B[n * st + b + 1];
            else v += bw * wE[pos + len] * B[(pos + len + 1) * st + b + 1];
          }
        }
        B[base + b] = v;
      }
    }
    const fw = this.filledCount; fw.fill(0, 0, n);
    const diffW = this.diffW; diffW.fill(0, 0, n + 1);
    for (let b = 0; b < k; b++) {
      const len = clue[b];
      for (let s = L.sLo[b]; s <= L.sHi[b]; s++) {
        const bw = bwTab[s * st + b]; if (bw < 0) continue;
        const pre = F[s * st + b]; if (!pre) continue;
        let suf = 0;
        if (s + len === n) suf = B[n * st + b + 1];
        else suf = wE[s + len] * B[(s + len + 1) * st + b + 1];
        if (suf) { const w = pre * bw * suf; for (let i = s; i < s + len; i++) fw[i] += w; }
      }
    }

    for (let i = 0; i < n; i++) outMarg[i] = cells[i] === FILLED ? 1 : cells[i] === EMPTY ? 0 : fw[i] / total;
    return true;
  }

  // Belief propagation over the row/column factor graph. Messages persist on this
  // (warm start across decimation rounds). Returns beliefs per cell, or null.
  bpBeliefs(grid, maxIter) {
    const W = this.W, H = this.H;
    if (!this.rowMsg) {
      this.rowMsg = Array.from({ length: H }, () => new Float64Array(W).fill(0.5));
      this.colMsg = Array.from({ length: W }, () => new Float64Array(H).fill(0.5));
      if (this.bpSeed) {
        const r = mulberry(this.bpSeed);
        for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) this.rowMsg[y][x] = 0.5 + (r() - 0.5) * 0.3;
        for (let x = 0; x < W; x++) for (let y = 0; y < H; y++) this.colMsg[x][y] = 0.5 + (r() - 0.5) * 0.3;
      }
    }
    // Clamp at 1e-4: tighter clamps let weighted DP products underflow to zero.
    const clamp = (p) => Math.min(1 - 1e-4, Math.max(1e-4, p));
    const alpha = this.bpAlpha ?? 0.5;
    const damp = alpha === 0.5
      ? (old, msg) => { const o = Math.sqrt((old / (1 - old)) * (msg / (1 - msg))); return o / (1 + o); }
      : alpha === 0.25
        ? (old, msg) => { const oo = old / (1 - old); const o = oo / Math.sqrt(Math.sqrt(oo / (msg / (1 - msg)))); return o / (1 + o); }
        : (old, msg) => { const o = Math.pow(old / (1 - old), 1 - alpha) * Math.pow(msg / (1 - msg), alpha); return o / (1 + o); };
    const w1 = new Float64Array(this.maxN), marg = new Float64Array(this.maxN);
    for (let iter = 0; iter < maxIter; iter++) {
      if (this.work > this.budget) return null;
      let maxChange = 0;
      // Row factors: weights from column messages.
      for (let y = 0; y < H; y++) {
        this.loadRow(grid, y);
        for (let x = 0; x < W; x++) w1[x] = grid[y * W + x] === FILLED ? 1 : grid[y * W + x] === EMPTY ? 0 : clamp(this.colMsg[x][y]);
        if (!this.lineWeighted(this.rowLines[y], w1, marg)) return null;
        for (let x = 0; x < W; x++) {
          if (grid[y * W + x] !== UNKNOWN) continue;
          const nu = clamp(this.colMsg[x][y]), m = clamp(marg[x]);
          const a = m / nu, b = (1 - m) / (1 - nu);
          const msg = a / (a + b);
          const old = this.rowMsg[y][x];
          const damped = damp(old, msg);
          this.rowMsg[y][x] = damped;
          maxChange = Math.max(maxChange, Math.abs(damped - old));
        }
      }
      // Column factors: weights from row messages.
      for (let x = 0; x < W; x++) {
        this.loadCol(grid, x);
        for (let y = 0; y < H; y++) w1[y] = grid[y * W + x] === FILLED ? 1 : grid[y * W + x] === EMPTY ? 0 : clamp(this.rowMsg[y][x]);
        if (!this.lineWeighted(this.colLines[x], w1, marg)) return null;
        for (let y = 0; y < H; y++) {
          if (grid[y * W + x] !== UNKNOWN) continue;
          const nu = clamp(this.rowMsg[y][x]), m = clamp(marg[y]);
          const a = m / nu, b = (1 - m) / (1 - nu);
          const msg = a / (a + b);
          const old = this.colMsg[x][y];
          const damped = damp(old, msg);
          this.colMsg[x][y] = damped;
          maxChange = Math.max(maxChange, Math.abs(damped - old));
        }
      }
      if (maxChange < 3e-4) break;
    }
    const beliefs = this.beliefsBuf;
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
      const i = y * W + x;
      if (grid[i] === FILLED) beliefs[i] = 1;
      else if (grid[i] === EMPTY) beliefs[i] = 0;
      else {
        const a = this.rowMsg[y][x] * this.colMsg[x][y];
        const b = (1 - this.rowMsg[y][x]) * (1 - this.colMsg[x][y]);
        beliefs[i] = a / (a + b);
      }
    }
    return beliefs;
  }

  // BP-guided decimation: fix the most confident cells, propagate, repeat.
  bpSolve(grid, threshold, alpha) {
    const W = this.W, H = this.H;
    this.bpAlpha = alpha ?? 0.5;
    this.rowMsg = null; this.colMsg = null;
    this.fixBelief = new Float64Array(grid.length).fill(0);
    let pr = this.propagate(grid, null);
    if (pr !== 'ok') return null;
    for (let round = 0; round < 300; round++) {
      const unk = this.countUnknown(grid);
      if (unk === 0) return grid;
      if (this.work > this.budget) return null;
      const beliefs = this.bpBeliefs(grid, round === 0 ? 25 : 8);
      if (!beliefs) { this.bpPartial = Int8Array.from(grid); return null; }
      // Threshold ladder: only near-certain fixes in the first rounds.
      const thr = round < 2 ? Math.max(threshold, 0.999) : threshold;
      const fixes = [];
      let bestIdx = -1, bestConf = -1, bestVal = EMPTY;
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] !== UNKNOWN) continue;
        const b = beliefs[i], conf = Math.abs(b - 0.5);
        if (conf > bestConf) { bestConf = conf; bestIdx = i; bestVal = b >= 0.5 ? FILLED : EMPTY; }
        if (b >= thr) fixes.push([i, FILLED, b]);
        else if (b <= 1 - thr) fixes.push([i, EMPTY, 1 - b]);
      }
      // No confident fix left: hand the residual to DFS instead of guessing here.
      if (fixes.length === 0) { this.bpPartial = Int8Array.from(grid); return null; }
      const snapshot = Int8Array.from(grid);
      const touched = [];
      for (const [i, v, conf] of fixes) { grid[i] = v; this.fixBelief[i] = conf; touched.push((i / W) | 0, H + (i % W)); }
      pr = this.propagate(grid, touched);
      if (pr === 'budget') { this.bpPartial = snapshot; return null; }
      if (pr !== 'ok') {
        // Batch contradicts: apply fixes one by one, most confident first, with
        // chronological backtracking. A fix that contradicts propagation is
        // flipped (a probing deduction); if both values contradict, an earlier
        // applied fix was wrong, so flip it and resume after it.
        grid.set(snapshot);
        fixes.sort((a, b) => b[2] - a[2] || a[0] - b[0]);
        const stack = []; // {fi, i, v, conf, before, flipped}
        let fi = 0, backtracks = 0, seqFail = null;
        while (fi < fixes.length) {
          if (this.work > this.budget) { seqFail = 'budget'; break; }
          const [i, v, conf] = fixes[fi];
          if (grid[i] !== UNKNOWN) { fi++; continue; }
          const x = i % W, y = (i / W) | 0;
          const g = Int8Array.from(grid); g[i] = v;
          const pr1 = this.propagate(g, [y, H + x]);
          if (pr1 === 'ok') { stack.push({ fi, i, v, conf, before: Int8Array.from(grid), flipped: false }); grid.set(g); this.fixBelief[i] = conf; fi++; continue; }
          if (pr1 === 'budget') { seqFail = 'budget'; break; }
          const g2 = Int8Array.from(grid); g2[i] = v === FILLED ? EMPTY : FILLED;
          const pr2 = this.propagate(g2, [y, H + x]);
          if (pr2 === 'ok') { stack.push({ fi, i, v: g2[i], conf, before: Int8Array.from(grid), flipped: true }); grid.set(g2); this.fixBelief[i] = conf; fi++; continue; }
          if (pr2 === 'budget') { seqFail = 'budget'; break; }
          // Both values contradict: backtrack to an earlier applied fix.
          let resumed = false;
          while (stack.length > 0 && backtracks < 80) {
            const top = stack.pop();
            grid.set(top.before);
            if (top.flipped) continue;
            backtracks++;
            const tx = top.i % W, ty = (top.i / W) | 0;
            const g3 = Int8Array.from(grid); g3[top.i] = top.v === FILLED ? EMPTY : FILLED;
            const pr3 = this.propagate(g3, [ty, H + tx]);
            if (pr3 === 'ok') { stack.push({ fi: top.fi, i: top.i, v: g3[top.i], conf: top.conf, before: Int8Array.from(grid), flipped: true }); grid.set(g3); fi = top.fi + 1; resumed = true; break; }
            if (pr3 === 'budget') { seqFail = 'budget'; break; }
          }
          if (seqFail) break;
          if (!resumed) { seqFail = 'contra'; break; }
        }
        if (seqFail) { this.bpPartial = snapshot; return null; }
      }
    }
    return null;
  }


  // BP-guided DFS: branch on the most confident BP cell, likelier value first.
  // BP fixes are branches here, so a wrong confident guess backtracks instead of poisoning a residual.
  bpDfs(grid, depth, init) {
    if (this.work > this.budget) return null;
    if (this.nodeLimit && this.nodes > this.nodeLimit) { this.searchTruncated = true; return null; }
    this.nodes = (this.nodes || 0) + 1;
    const pr = this.propagate(grid, init ?? null);
    if (pr !== 'ok') return null;
    if (this.countUnknown(grid) === 0) return grid;
    const beliefs = this.bpBeliefs(grid, depth === 0 ? 40 : 4);
    if (!beliefs) return null;
    let bestIdx = -1, bestConf = -1, bestVal = EMPTY;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] !== UNKNOWN) continue;
      const conf = Math.abs(beliefs[i] - 0.5);
      if (conf > bestConf) { bestConf = conf; bestIdx = i; bestVal = beliefs[i] >= 0.5 ? FILLED : EMPTY; }
    }
    const W = this.W, H = this.H;
    const bx = bestIdx % W, by = (bestIdx / W) | 0;
    for (const v of [bestVal, bestVal === FILLED ? EMPTY : FILLED]) {
      if (this.work > this.budget) return null;
      const g = Int8Array.from(grid); g[bestIdx] = v;
      const res = this.bpDfs(g, depth + 1, [by, H + bx]);
      if (res) return res;
    }
    return null;
  }

  loadAssignRowFrom(A, y) { for (let x = 0; x < this.W; x++) { this.lineCells[x] = A[y * this.W + x]; this.fixedLine[x] = 0; } }
  loadAssignColFrom(A, x) { for (let y = 0; y < this.H; y++) { this.lineCells[y] = A[y * this.W + x]; this.fixedLine[y] = 0; } }

  // Min-flip line DP for local search. lineCells = current assignment (EMPTY/FILLED),
  // fixedLine[i] = 1 when cell i may not flip. Fills outDelta[i] = change in this line's
  // min-flip cost if cell i flips. Returns the line's min-flip cost (0 = line satisfied).
  lineFlip(L, outDelta) {
    this.work++;
    const n = L.n, k = L.k, clue = L.clue, st = k + 1, INF = 999;
    const F = this.MF, B = this.MB, A = this.lineCells, fx = this.fixedLine;
    const pFE = this.prefFE, pAE = this.prefAE;
    pFE[0] = 0; pAE[0] = 0;
    for (let i = 0; i < n; i++) {
      pFE[i + 1] = pFE[i] + (fx[i] && A[i] === EMPTY ? 1 : 0);
      pAE[i + 1] = pAE[i] + (A[i] === EMPTY ? 1 : 0);
    }
    const blockOk = (s, len) => pFE[s + len] - pFE[s] === 0 && (s + len === n || !(fx[s + len] && A[s + len] === FILLED));
    const blockCost = (s, len) => (pAE[s + len] - pAE[s]) + (s + len < n && A[s + len] === FILLED ? 1 : 0);
    // Placement table: pc[s*st+b] = block cost, or -1 when the placement is invalid.
    const pc = this.placeCost;
    for (let b = 0; b < k; b++) {
      const len = clue[b];
      for (let s = L.sLo[b]; s <= L.sHi[b]; s++) pc[s * st + b] = blockOk(s, len) ? blockCost(s, len) : -1;
    }
    F.fill(INF, 0, (n + 1) * st); F[0] = 0;
    for (let pos = 0; pos <= n; pos++) {
      const base = pos * st;
      const canE = pos < n && !(fx[pos] && A[pos] === FILLED);
      const eCost = pos < n && A[pos] === FILLED ? 1 : 0;
      for (let b = L.bLo[pos]; b <= L.bHi[pos]; b++) {
        const v = F[base + b]; if (v >= INF) continue;
        if (canE) {
          const t = (pos + 1) * st + b, nv = v + eCost;
          if (nv < F[t]) F[t] = nv;
        }
        if (b < k) {
          const c = pc[base + b];
          if (c >= 0) {
            const len = clue[b];
            const t = (pos + len === n ? n : pos + len + 1) * st + b + 1, nv = v + c;
            if (nv < F[t]) F[t] = nv;
          }
        }
      }
    }
    const total = F[n * st + k];
    B.fill(INF, 0, (n + 1) * st); B[n * st + k] = 0;
    for (let pos = n - 1; pos >= 0; pos--) {
      const base = pos * st;
      const canE = !(fx[pos] && A[pos] === FILLED);
      const eCost = A[pos] === FILLED ? 1 : 0;
      for (let b = L.bLo[pos]; b <= L.bHi[pos]; b++) {
        let v = INF;
        if (canE) v = Math.min(v, eCost + B[(pos + 1) * st + b]);
        if (b < k) {
          const c = pc[base + b];
          if (c >= 0) { const len = clue[b]; v = Math.min(v, c + B[(pos + len === n ? n : pos + len + 1) * st + b + 1]); }
        }
        B[base + b] = v;
      }
    }
    const F0 = this.F0, F1 = this.F1;
    F0.fill(INF, 0, n); F1.fill(INF, 0, n);
    // Range chmin for F1: sweep placements with a frequency table over cand
    // values (costs are small integers, capped well under the table size).
    const evAdd = this.evAdd, evDel = this.evDel;
    for (let i = 0; i <= n; i++) { evAdd[i].length = 0; evDel[i].length = 0; }
    for (let b = 0; b < k; b++) {
      const len = clue[b];
      for (let s = L.sLo[b]; s <= L.sHi[b]; s++) {
        const c = pc[s * st + b]; if (c < 0) continue;
        const pre = F[s * st + b]; if (pre >= INF) continue;
        const suf = B[(s + len === n ? n : s + len + 1) * st + b + 1]; if (suf >= INF) continue;
        const cand = pre + c + suf;
        evAdd[s].push(cand); evDel[s + len].push(cand);
        if (s + len < n && cand < F0[s + len]) F0[s + len] = cand; // separator cell
      }
    }
    const freq = this.candFreq; freq.fill(0);
    let curMin = INF;
    for (let i = 0; i < n; i++) {
      for (const c of evAdd[i]) { freq[c]++; if (c < curMin) curMin = c; }
      for (const c of evDel[i]) { freq[c]--; if (c === curMin && !freq[c]) { while (curMin < INF && !freq[curMin]) curMin++; } }
      F1[i] = curMin;
    }
    for (let i = 0; i < n; i++) {
      if (!(fx[i] && A[i] === FILLED)) {
        const ec = A[i] === FILLED ? 1 : 0;
        for (let b = L.bLo[i]; b <= L.bHi[i]; b++) {
          const cand = F[i * st + b] + ec + B[(i + 1) * st + b];
          if (cand < F0[i]) F0[i] = cand;
        }
      }
      const same = A[i] === FILLED ? F1[i] : F0[i];
      const other = A[i] === FILLED ? F0[i] : F1[i];
      outDelta[i] = Math.min(same + 1, other - 1) - total;
    }
    return total;
  }

  // Completions of a line within maxExtra flips of the closest one. Call right after
  // lineFlip(L, ...) with the same line loaded (MF/MB/prefix tables still valid).
  lineCompletionsNear(L, maxExtra, limit) {
    const n = L.n, k = L.k, clue = L.clue, st = k + 1, INF = 999;
    const F = this.MF, B = this.MB, A = this.lineCells, fx = this.fixedLine;
    const pFE = this.prefFE, pAE = this.prefAE;
    const minCost = F[n * st + k];
    if (minCost >= INF) return [];
    const blockOk = (s, len) => pFE[s + len] - pFE[s] === 0 && (s + len === n || !(fx[s + len] && A[s + len] === FILLED));
    const blockCost = (s, len) => (pAE[s + len] - pAE[s]) + (s + len < n && A[s + len] === FILLED ? 1 : 0);
    const out = [];
    const cur = new Int8Array(n);
    let nodes = 0;
    const dfs = (pos, b, cost) => {
      if (out.length >= limit || ++nodes > 2000) return;
      if (cost + B[pos * st + b] > minCost + maxExtra) return;
      if (pos === n) { if (b === k) out.push(Int8Array.from(cur)); return; }
      const opts = [];
      if (!(fx[pos] && A[pos] === FILLED)) opts.push([cost + (A[pos] === FILLED ? 1 : 0) + B[(pos + 1) * st + b], 0]);
      if (b < k) {
        const len = clue[b];
        if (pos + len <= n && blockOk(pos, len)) {
          const next = pos + len === n ? n : pos + len + 1;
          opts.push([cost + blockCost(pos, len) + B[next * st + b + 1], 1]);
        }
      }
      opts.sort((a, b2) => a[0] - b2[0]);
      for (const [, kind] of opts) {
        if (kind === 0) { cur[pos] = EMPTY; dfs(pos + 1, b, cost + (A[pos] === FILLED ? 1 : 0)); }
        else {
          const len = clue[b];
          for (let i = pos; i < pos + len; i++) cur[i] = FILLED;
          if (pos + len < n) cur[pos + len] = EMPTY;
          dfs(pos + len === n ? n : pos + len + 1, b + 1, cost + blockCost(pos, len));
        }
        if (out.length >= limit) return;
      }
    };
    dfs(0, 0, 0);
    this.work += Math.ceil(nodes / 80);
    return out;
  }

  // Min-conflicts local search with exact line-repair moves and ILS restarts.
  // fixedGrid marks cells that may not flip (known cells); beliefs seed the start.
  localSearch(fixedGrid, beliefs, seed, initA) {
    const W = this.W, H = this.H, cells = W * H;
    let s = seed >>> 0;
    const rng = () => { s = (s + 0x6D2B79F5) >>> 0; let t = s; t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61); return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
    const A = new Int8Array(cells);
    const fixed = new Uint8Array(cells);
    for (let i = 0; i < cells; i++) {
      if (fixedGrid[i] !== UNKNOWN) { A[i] = fixedGrid[i]; fixed[i] = 1; }
      else if (initA) A[i] = initA[i];
      else A[i] = beliefs && beliefs[i] >= 0.5 ? FILLED : EMPTY;
    }
    const rowDelta = [], colDelta = [], rowCost = new Int16Array(H), colCost = new Int16Array(W);
    const loadAssignRow = (y) => { for (let x = 0; x < W; x++) { this.lineCells[x] = A[y * W + x]; this.fixedLine[x] = fixed[y * W + x]; } };
    const loadAssignCol = (x) => { for (let y = 0; y < H; y++) { this.lineCells[y] = A[y * W + x]; this.fixedLine[y] = fixed[y * W + x]; } };
    const recomputeAll = () => {
      let tot = 0;
      for (let y = 0; y < H; y++) { loadAssignRow(y); if (!rowDelta[y]) rowDelta[y] = new Int16Array(W); rowCost[y] = this.lineFlip(this.rowLines[y], rowDelta[y]); tot += rowCost[y]; }
      for (let x = 0; x < W; x++) { loadAssignCol(x); if (!colDelta[x]) colDelta[x] = new Int16Array(H); colCost[x] = this.lineFlip(this.colLines[x], colDelta[x]); tot += colCost[x]; }
      return tot;
    };
    let total = recomputeAll();
    let bestCost = total, bestA = Int8Array.from(A), lastImprove = 0, restarts = 0;
    const tabu = new Int32Array(cells).fill(-1000000);
    const unsat = [];
    for (let step = 0; ; step++) {
      if (total === 0) return A;
      if (this.work > this.budget) { if (this.lsBestCost === undefined || bestCost < this.lsBestCost) { this.lsBest = bestA; this.lsBestCost = bestCost; } return null; }
      unsat.length = 0;
      for (let y = 0; y < H; y++) if (rowCost[y] > 0) unsat.push(y);
      for (let x = 0; x < W; x++) if (colCost[x] > 0) unsat.push(H + x);
      if (unsat.length === 0) return A; // total==0 equivalent; safety
      // Occasional whole-line move: set an unsatisfied line to a near-closest completion
      // when the crossing lines gain more than the line itself loses.
      if (rng() < 0.03) {
        const lc = unsat[(rng() * unsat.length) | 0];
        const isRow = lc < H;
        const L = isRow ? this.rowLines[lc] : this.colLines[lc - H];
        if (isRow) loadAssignRow(lc); else loadAssignCol(lc - H);
        const lineCostNow = this.lineFlip(L, this.tmpDelta);
        const comps = this.lineCompletionsNear(L, 2, 6);
        // Rank completions by approximate delta from cached crossing deltas,
        // then exact-evaluate only the best one.
        let approxBest = Infinity, approxChanged = null;
        for (const comp of comps) {
          const changed = [];
          let approx = -lineCostNow;
          for (let i = 0; i < L.n; i++) {
            const idx = isRow ? lc * W + i : i * W + (lc - H);
            if (comp[i] !== A[idx]) { changed.push(idx); approx += isRow ? colDelta[idx % W][lc] : rowDelta[(idx / W) | 0][lc - H]; }
          }
          if (changed.length && approx < approxBest) { approxBest = approx; approxChanged = changed; }
        }
        let bestDelta = Infinity, bestChanged = null;
        if (approxChanged && approxBest < 2) {
          let delta = -lineCostNow;
          for (const idx of approxChanged) {
            const x = idx % W, y = (idx / W) | 0;
            A[idx] ^= 1;
            let nc;
            if (isRow) { loadAssignCol(x); nc = this.lineFlip(this.colLines[x], this.tmpDelta); delta += nc - colCost[x]; }
            else { loadAssignRow(y); nc = this.lineFlip(this.rowLines[y], this.tmpDelta); delta += nc - rowCost[y]; }
            A[idx] ^= 1;
          }
          bestDelta = delta; bestChanged = approxChanged;
        }
        if (bestChanged && bestDelta < 0) {
          for (const idx of bestChanged) { A[idx] ^= 1; tabu[idx] = step + 10 + ((rng() * 15) | 0); }
          if (isRow) { loadAssignRow(lc); rowCost[lc] = this.lineFlip(this.rowLines[lc], rowDelta[lc]); }
          else { loadAssignCol(lc - H); colCost[lc - H] = this.lineFlip(this.colLines[lc - H], colDelta[lc - H]); }
          for (const idx of bestChanged) {
            const x = idx % W, y = (idx / W) | 0;
            if (isRow) { loadAssignCol(x); colCost[x] = this.lineFlip(this.colLines[x], colDelta[x]); }
            else { loadAssignRow(y); rowCost[y] = this.lineFlip(this.rowLines[y], rowDelta[y]); }
          }
          total += bestDelta;
          if (total < bestCost) { bestCost = total; bestA = Int8Array.from(A); lastImprove = step; }
          continue;
        }
      }
      const code = unsat[(rng() * unsat.length) | 0];
      // Candidate cells: usually every cell of every unsatisfied line (steepest descent
      // on cached deltas), sometimes just the chosen line (min-conflicts flavour).
      let bestDelta = Infinity; const bestCells = [];
      const consider = (idx) => {
        if (fixed[idx]) return;
        const x = idx % W, y = (idx / W) | 0;
        const delta = rowDelta[y][x] + colDelta[x][y];
        if (tabu[idx] > step && total + delta >= bestCost) return;
        if (delta < bestDelta) { bestDelta = delta; bestCells.length = 0; bestCells.push(idx); }
        else if (delta === bestDelta) bestCells.push(idx);
      };
      if (rng() < 0.7) {
        for (const c of unsat) {
          if (c < H) { for (let x = 0; x < W; x++) consider(c * W + x); }
          else { const x = c - H; for (let y = 0; y < H; y++) consider(y * W + x); }
        }
      } else if (code < H) { for (let x = 0; x < W; x++) consider(code * W + x); }
      else { const x = code - H; for (let y = 0; y < H; y++) consider(y * W + x); }
      let pick;
      if (bestDelta >= 0 && step - lastImprove > 120 && step % 40 === 0) {
        // Pair-flip escape: at a plateau, try flipping two promising cells of one
        // unsatisfied line together. Pair delta = exact shared-line delta (one DP)
        // plus cached crossing deltas (exact: the two crossing lines are distinct).
        const lc2 = unsat[(rng() * unsat.length) | 0];
        const isRow2 = lc2 < H;
        const cand = [];
        if (isRow2) { for (let x = 0; x < W; x++) { const idx = lc2 * W + x; if (!fixed[idx] && rowDelta[lc2][x] + colDelta[x][lc2] <= 1) cand.push(idx); } }
        else { const x = lc2 - H; for (let y = 0; y < H; y++) { const idx = y * W + x; if (!fixed[idx] && rowDelta[y][x] + colDelta[x][y] <= 1) cand.push(idx); } }
        cand.sort((a, b) => (rowDelta[(a / W) | 0][a % W] + colDelta[a % W][(a / W) | 0]) - (rowDelta[(b / W) | 0][b % W] + colDelta[b % W][(b / W) | 0]) || a - b);
        if (cand.length > 12) cand.length = 12;
        let pairBest = Infinity, pairPick = null;
        for (let a = 0; a < cand.length; a++) for (let b = a + 1; b < cand.length; b++) {
          const i1 = cand[a], i2 = cand[b];
          A[i1] ^= 1; A[i2] ^= 1;
          let d;
          if (isRow2) {
            loadAssignRow(lc2); d = this.lineFlip(this.rowLines[lc2], this.tmpDelta) - rowCost[lc2] + colDelta[i1 % W][lc2] + colDelta[i2 % W][lc2];
          } else {
            const x = lc2 - H;
            loadAssignCol(x); d = this.lineFlip(this.colLines[x], this.tmpDelta) - colCost[x] + rowDelta[(i1 / W) | 0][x] + rowDelta[(i2 / W) | 0][x];
          }
          A[i1] ^= 1; A[i2] ^= 1;
          if (d < pairBest) { pairBest = d; pairPick = [i1, i2]; }
        }
        if (pairPick && (pairBest < 0 || (pairBest === 0 && rng() < 0.4))) {
          const [i1, i2] = pairPick;
          A[i1] ^= 1; A[i2] ^= 1;
          tabu[i1] = step + 10 + ((rng() * 15) | 0); tabu[i2] = step + 10 + ((rng() * 15) | 0);
          const linesToFix = new Set([((i1 / W) | 0), H + (i1 % W), ((i2 / W) | 0), H + (i2 % W)]);
          for (const c of linesToFix) {
            if (c < H) { const old = rowCost[c]; loadAssignRow(c); rowCost[c] = this.lineFlip(this.rowLines[c], rowDelta[c]); total += rowCost[c] - old; }
            else { const x = c - H, old = colCost[x]; loadAssignCol(x); colCost[x] = this.lineFlip(this.colLines[x], colDelta[x]); total += colCost[x] - old; }
          }
          if (total < bestCost) { bestCost = total; bestA = Int8Array.from(A); lastImprove = step; }
          continue;
        }
      }
      if (bestCells.length === 0 || (bestDelta > 0 && rng() < 0.25)) {
        // Random walk: flip a random flippable cell of the line.
        const lineCellsIdx = [];
        if (code < H) { for (let x = 0; x < W; x++) if (!fixed[code * W + x]) lineCellsIdx.push(code * W + x); }
        else { const x = code - H; for (let y = 0; y < H; y++) if (!fixed[y * W + x]) lineCellsIdx.push(y * W + x); }
        if (lineCellsIdx.length === 0) continue;
        pick = lineCellsIdx[(rng() * lineCellsIdx.length) | 0];
      } else pick = bestCells[(rng() * bestCells.length) | 0];
      const px = pick % W, py = (pick / W) | 0;
      A[pick] ^= 1;
      tabu[pick] = step + 10 + ((rng() * 15) | 0);
      const oldRC = rowCost[py], oldCC = colCost[px];
      loadAssignRow(py); rowCost[py] = this.lineFlip(this.rowLines[py], rowDelta[py]);
      loadAssignCol(px); colCost[px] = this.lineFlip(this.colLines[px], colDelta[px]);
      total += (rowCost[py] + colCost[px]) - (oldRC + oldCC);
      if (total < bestCost) { bestCost = total; bestA = Int8Array.from(A); lastImprove = step; }
      if (step - lastImprove > 1500) {
        restarts++;
        if (restarts % 3 === 0 && beliefs) {
          // Fresh start sampled from the beliefs.
          for (let i = 0; i < cells; i++) if (!fixed[i]) A[i] = rng() < beliefs[i] ? FILLED : EMPTY;
          total = recomputeAll();
        } else {
          // Restart from the best assignment, perturbed inside unsatisfied lines.
          A.set(bestA);
          total = recomputeAll();
          const pool = [];
          for (let y = 0; y < H; y++) if (rowCost[y] > 0) for (let x = 0; x < W; x++) if (!fixed[y * W + x]) pool.push(y * W + x);
          for (let x = 0; x < W; x++) if (colCost[x] > 0) for (let y = 0; y < H; y++) if (!fixed[y * W + x]) pool.push(y * W + x);
          const flips = (8 + ((rng() * 24) | 0)) * (restarts % 5 === 0 ? 3 : 1);
          for (let p = 0; p < flips && pool.length; p++) A[pool[(rng() * pool.length) | 0]] ^= 1;
          total = recomputeAll();
        }
        if (total < bestCost) { bestCost = total; bestA = Int8Array.from(A); }
        tabu.fill(-1000000);
        lastImprove = step;
      }
    }
  }

  loadRow(grid, y) { const W = this.W; for (let x = 0; x < W; x++) this.lineCells[x] = grid[y * W + x]; }
  loadCol(grid, x) { const W = this.W; for (let y = 0; y < this.H; y++) this.lineCells[y] = grid[y * W + x]; }

  // Propagate to fixed point. Mutates grid. Queue of encoded lines: row y => y, col x => H + x.
  // initial: array of line codes to start from, or null for all.
  propagate(grid, initial) {
    const W = this.W, H = this.H;
    const inQ = this.propInQ, queue = this.propQ;
    inQ.fill(0);
    let head = 0, tail = 0;
    const push = (code) => { if (!inQ[code]) { inQ[code] = 1; queue[tail++] = code; } };
    if (initial) for (const c of initial) push(c);
    else { for (let y = 0; y < H; y++) push(y); for (let x = 0; x < W; x++) push(H + x); }
    while (head < tail) {
      if (this.work > this.budget) return 'budget';
      const code = queue[head++]; inQ[code] = 0;
      if (code < H) {
        const y = code; this.loadRow(grid, y);
        if (!this.lineSolve(this.rowLines[y])) { this.propContraLine = code; return 'contra'; }
        for (let x = 0; x < W; x++) {
          const f = this.lineForced[x];
          if (f !== UNKNOWN && grid[y * W + x] === UNKNOWN) { grid[y * W + x] = f; push(H + x); }
        }
      } else {
        const x = code - H; this.loadCol(grid, x);
        if (!this.lineSolve(this.colLines[x])) { this.propContraLine = code; return 'contra'; }
        for (let y = 0; y < H; y++) {
          const f = this.lineForced[y];
          if (f !== UNKNOWN && grid[y * W + x] === UNKNOWN) { grid[y * W + x] = f; push(y); }
        }
      }
    }
    return 'ok';
  }





  countUnknown(grid) { let u = 0; for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) u++; return u; }

  // Connected components of unknown cells (linked by shared row/column).
  // Components are independent: every line's unknowns lie in a single component.
  components(grid) {
    const W = this.W, H = this.H;
    const parent = this.compParent; parent.fill(-1);
    const find = (a) => { while (parent[a] !== a) { parent[a] = parent[parent[a]]; a = parent[a]; } return a; };
    const union = (a, b) => { a = find(a); b = find(b); if (a !== b) parent[b] = a; };
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) parent[i] = i;
    for (let y = 0; y < H; y++) { let first = -1; for (let x = 0; x < W; x++) { const i = y * W + x; if (grid[i] === UNKNOWN) { if (first < 0) first = i; else union(first, i); } } }
    for (let x = 0; x < W; x++) { let first = -1; for (let y = 0; y < H; y++) { const i = y * W + x; if (grid[i] === UNKNOWN) { if (first < 0) first = i; else union(first, i); } } }
    const groups = new Map();
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) { const r = find(i); if (!groups.has(r)) groups.set(r, []); groups.get(r).push(i); }
    return [...groups.values()];
  }

  // Counts per line (capped). Returns {rowCounts, colCounts}
  lineCounts(grid, cap) {
    const rc = new Array(this.H), cc = new Array(this.W);
    for (let y = 0; y < this.H; y++) { this.loadRow(grid, y); rc[y] = this.lineCount(this.rowLines[y], cap); }
    for (let x = 0; x < this.W; x++) { this.loadCol(grid, x); cc[x] = this.lineCount(this.colLines[x], cap); }
    return { rc, cc };
  }

  // Probing: try both values of candidate cells with full propagation.
  // Mutates grid with proven deductions. Returns 'ok' | 'contra' | 'budget'.
  probe(grid, maxCandidates, scope, workLimit) {
    const W = this.W, H = this.H;
    const workStart = this.work;
    for (let pass = 0; pass < 3; pass++) {
      if (this.work > this.budget) return 'budget';
      const { rc, cc } = this.lineCounts(grid, 1e18);
      // Candidate cells: unknown, tightest line first (log completion count).
      const cand = [];
      for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
        const idx = y * W + x;
        if (grid[idx] !== UNKNOWN) continue;
        if (scope && !scope.has(idx)) continue;
        cand.push([Math.min(Math.log10(rc[y] + 1), Math.log10(cc[x] + 1)), idx]);
      }
      if (cand.length === 0) return 'ok';
      cand.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      const limit = Math.min(cand.length, maxCandidates);
      let progressed = false;
      for (let ci = 0; ci < limit; ci++) {
        if (this.work > this.budget) return 'budget';
        if (workLimit && this.work - workStart > workLimit) return 'ok';
        const idx = cand[ci][1];
        if (grid[idx] !== UNKNOWN) continue;
        const x = idx % W, y = (idx / W) | 0;
        const init = [y, H + x];
        const g1 = this.scratch1; g1.set(grid); g1[idx] = FILLED;
        const r1 = this.propagate(g1, init);
        if (r1 === 'budget') return 'budget';
        const g0 = this.scratch2; g0.set(grid); g0[idx] = EMPTY;
        const r0 = this.propagate(g0, init);
        if (r0 === 'budget') return 'budget';
        if (r1 === 'contra' && r0 === 'contra') { this.probeContraCell = idx; return 'contra'; }
        if (r1 === 'contra' || r0 === 'contra') {
          grid[idx] = r1 === 'contra' ? EMPTY : FILLED;
          const pr = this.propagate(grid, init);
          if (pr === 'contra') { this.probeContraCell = idx; return 'contra'; }
          if (pr !== 'ok') return pr;
          progressed = true;
          continue;
        }
        // Intersection deductions: cells forced the same way under both values.
        const touched = [];
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && g1[i] !== UNKNOWN && g1[i] === g0[i]) {
            grid[i] = g1[i];
            touched.push((i / W) | 0, H + (i % W));
          }
        }
        if (touched.length) {
          const pr = this.propagate(grid, touched);
          if (pr === 'contra') { this.probeContraCell = idx; return 'contra'; }
          if (pr !== 'ok') return pr;
          progressed = true;
        }
      }
      if (!progressed) return 'ok';
    }
    return 'ok';
  }

  // Enumerate completions of a line (up to limit), guided by the backward table.
  enumerateLine(L, limit) {
    if (!this.lineSolve(L)) return [];
    const n = L.n, k = L.k, clue = L.clue, st = k + 1;
    const G = this.G, cells = this.lineCells, pref = this.pref;
    const out = [];
    const cur = new Int8Array(n);
    const dfs = (pos, b) => {
      if (out.length >= limit) return;
      if (pos === n) { if (b === k) out.push(Int8Array.from(cur)); return; }
      // Block placement first: blocks as early as possible come first.
      if (b < k) {
        const len = clue[b];
        if (pos + len <= n && pref[pos + len] - pref[pos] === 0) {
          const leads = pos + len === n ? b + 1 === k : cells[pos + len] !== FILLED && G[(pos + len + 1) * st + b + 1];
          if (leads) {
            for (let i = pos; i < pos + len; i++) cur[i] = FILLED;
            if (pos + len < n) cur[pos + len] = EMPTY;
            dfs(pos + len === n ? n : pos + len + 1, b + 1);
            if (out.length >= limit) return;
          }
        }
      }
      if (cells[pos] !== FILLED && G[(pos + 1) * st + b]) { cur[pos] = EMPTY; dfs(pos + 1, b); }
    };
    dfs(0, 0);
    return out;
  }

  // DFS search. Returns solved grid or null. init: lines to propagate from (null = all).
  // scope: optional Set of cell indices this call must solve (one component); null = whole grid.
  search(grid, depth, init, scope) {
    if (this.work > this.budget) return null;
    this.nodes = (this.nodes || 0) + 1;
    const scopeUnknown = () => {
      if (!scope) return this.countUnknown(grid);
      let u = 0; for (const i of scope) if (grid[i] === UNKNOWN) u++;
      return u;
    };
    if (this.nodeLimit && this.nodes > this.nodeLimit) { this.searchTruncated = true; return null; }
    const pr = this.propagate(grid, init ?? null);
    if (pr !== 'ok') return null;
    if (scopeUnknown() === 0) return grid;
    const probeLimit = this.guideGrid ? (depth === 0 ? 40 : 15) : scope ? (depth <= 1 ? 300 : 60) : depth === 0 ? 200 : depth <= 2 ? 120 : depth <= 5 ? 60 : 25;
    const pbr = this.probe(grid, probeLimit, scope, this.guideGrid ? (depth === 0 ? 200 : 80) : depth === 0 ? 4000 : depth <= 2 ? 2000 : 800);
    if (pbr !== 'ok') return null;
    if (scopeUnknown() === 0) return grid;

    // Independent components: solve each on its own so backtracking never thrashes across them.
    if (!scope) {
      const comps = this.components(grid);
      if (comps.length > 1) {
        comps.sort((a, b) => a.length - b.length);
        for (const comp of comps) {
          const compSet = new Set(comp);
          const lines = [];
          for (const i of comp) lines.push((i / this.W) | 0, this.H + (i % this.W));
          const res = this.search(Int8Array.from(grid), depth + 1, lines, compSet);
          if (!res) return null;
          for (const i of comp) grid[i] = res[i];
        }
        return grid;
      }
    }

    // Per-line completion counts; probabilities only for the branching line and its crossings.
    const W = this.W, H = this.H;
    const rowP = this.rowPbuf, colP = this.colPbuf;
    const { rc, cc } = this.lineCounts(grid, 1e18);
    const clampP = (p) => Math.min(1 - 1e-9, Math.max(1e-9, p));
    const beliefs = !this.guideGrid && depth <= 2 ? this.bpBeliefs(grid, depth === 0 ? 15 : 6) : null;

    // Branching line: smallest completion count above 1 (within scope when scoped).
    const lineInScope = (code) => {
      if (!scope) return true;
      if (code < H) { for (let x = 0; x < W; x++) if (scope.has(code * W + x) && grid[code * W + x] === UNKNOWN) return true; }
      else { const x = code - H; for (let y = 0; y < H; y++) if (scope.has(y * W + x) && grid[y * W + x] === UNKNOWN) return true; }
      return false;
    };
    let bestCode = -1, bestCount = Infinity;
    for (let y = 0; y < H; y++) if (rc[y] > 1 && rc[y] < bestCount && lineInScope(y)) { bestCount = rc[y]; bestCode = y; }
    for (let x = 0; x < W; x++) if (cc[x] > 1 && cc[x] < bestCount && lineInScope(H + x)) { bestCount = cc[x]; bestCode = H + x; }
    if (bestCode < 0) return null;
    if (this.searchSeed) {
      // Restart mode: pick a near-best branching line at random (seeded).
      const cand = [];
      const lim = Math.max(16, bestCount * 4);
      for (let y = 0; y < H; y++) if (rc[y] > 1 && rc[y] <= lim && lineInScope(y)) cand.push(y);
      for (let x = 0; x < W; x++) if (cc[x] > 1 && cc[x] <= lim && lineInScope(H + x)) cand.push(H + x);
      if (cand.length > 1) { bestCode = cand[(this.rng() * cand.length) | 0]; bestCount = bestCode < H ? rc[bestCode] : cc[bestCode - H]; }
    }
    if (!beliefs) {
      if (bestCode < H) {
        this.loadRow(grid, bestCode); this.lineProb(this.rowLines[bestCode], rowP[bestCode]);
        for (let x = 0; x < W; x++) { this.loadCol(grid, x); this.lineProb(this.colLines[x], colP[x]); }
      } else {
        const bx = bestCode - H;
        this.loadCol(grid, bx); this.lineProb(this.colLines[bx], colP[bx]);
        for (let y = 0; y < H; y++) { this.loadRow(grid, y); this.lineProb(this.rowLines[y], rowP[y]); }
      }
    }
    const combined = (x, y) => {
      if (beliefs) return beliefs[y * W + x];
      const a = clampP(rowP[y][x]), b = clampP(colP[x][y]);
      const odds = (a / (1 - a)) * (b / (1 - b));
      return odds / (1 + odds);
    };

    if (bestCount <= 96) {
      // Branch on every completion of that line, most likely first (crossing-line probabilities).
      let completions;
      if (bestCode < H) { this.loadRow(grid, bestCode); completions = this.enumerateLine(this.rowLines[bestCode], 128); }
      else { this.loadCol(grid, bestCode - H); completions = this.enumerateLine(this.colLines[bestCode - H], 128); }
      const scored = completions.map((comp, ci) => {
        let score = 0;
        if (bestCode < H) { const y = bestCode; for (let x = 0; x < W; x++) { const p = clampP(combined(x, y)); score += comp[x] === FILLED ? Math.log(p) : Math.log(1 - p); } }
        else { const x = bestCode - H; for (let y = 0; y < H; y++) { const p = clampP(combined(x, y)); score += comp[y] === FILLED ? Math.log(p) : Math.log(1 - p); } }
        if (this.guideGrid) {
          if (bestCode < H) { const y = bestCode; for (let x = 0; x < W; x++) score += comp[x] === this.guideGrid[y * W + x] ? 0.6 : -0.6; }
          else { const x = bestCode - H; for (let y = 0; y < H; y++) score += comp[y] === this.guideGrid[y * W + x] ? 0.6 : -0.6; }
        }
        if (this.searchSeed) score += this.rng() * 6;
        return { comp, score, ci };
      });
      scored.sort((a, b) => b.score - a.score || a.ci - b.ci);
      for (const { comp } of scored) {
        if (this.work > this.budget) return null;
        const g = Int8Array.from(grid);
        const initLines = [bestCode];
        if (bestCode < H) { const y = bestCode; for (let x = 0; x < W; x++) { if (g[y * W + x] === UNKNOWN) initLines.push(H + x); g[y * W + x] = comp[x]; } }
        else { const x = bestCode - H; for (let y = 0; y < H; y++) { if (g[y * W + x] === UNKNOWN) initLines.push(y); g[y * W + x] = comp[y]; } }
        const res = this.search(g, depth + 1, initLines, scope);
        if (res) return res;
      }
      return null;
    }

    // Branch on the most uncertain cell of the best line; likelier value first.
    let bestIdx = -1, bestEnt = -1, bestPc = 0.5;
    const topCells = [];
    const consider = (idx) => {
      const x = idx % W, y = (idx / W) | 0;
      const pc = combined(x, y);
      const ent = -(pc * Math.log(pc) + (1 - pc) * Math.log(1 - pc));
      if (ent > bestEnt) { bestEnt = ent; bestIdx = idx; bestPc = pc; }
      if (this.searchSeed) { topCells.push({ idx, ent, pc }); }
    };
    if (bestCode < H) { const y = bestCode; for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) consider(y * W + x); }
    else { const x = bestCode - H; for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) consider(y * W + x); }
    if (this.searchSeed && topCells.length > 1) {
      topCells.sort((a, b) => b.ent - a.ent);
      const pick = topCells[(this.rng() * Math.min(3, topCells.length)) | 0];
      bestIdx = pick.idx; bestPc = pick.pc;
      if (this.rng() < 0.25) bestPc = 1 - bestPc;
    }
    const bx = bestIdx % W, by = (bestIdx / W) | 0;
    const firstVal = this.guideGrid ? this.guideGrid[bestIdx] : (bestPc >= 0.5 ? FILLED : EMPTY);
    for (const v of firstVal === FILLED ? [FILLED, EMPTY] : [EMPTY, FILLED]) {
      if (this.work > this.budget) return null;
      const g = Int8Array.from(grid); g[bestIdx] = v;
      const res = this.search(g, depth + 1, [by, H + bx], scope);
      if (res) return res;
    }
    return null;
  }



  // Feasible starts for block b of line L given current lineCells (after a
  // lineSolve call on L, F/G tables valid). Returns array of starts.
  feasibleStarts(L, b) {
    const n = L.n, k = L.k, clue = L.clue, st = k + 1;
    const F = this.F, G = this.G, cells = this.lineCells, pref = this.pref;
    const len = clue[b];
    const out = [];
    for (let s = L.sLo[b]; s <= L.sHi[b]; s++) {
      if (!F[s * st + b] || pref[s + len] - pref[s] !== 0) continue;
      const leads = s + len === n ? b + 1 === k : cells[s + len] !== FILLED && G[(s + len + 1) * st + b + 1];
      if (leads) out.push(s);
    }
    return out;
  }


  // LS-guided discrepancy DFS (light nodes: propagation only). Branches on
  // the tightest line that disagrees with the guide, completions in Hamming
  // order, prunes beyond distance D from the guide.
  searchLS2(grid, depth, init, guide, D, distSoFar) {
    if (this.work > this.budget) return null;
    this.nodes = (this.nodes || 0) + 1;
    if (this.nodeLimit && this.nodes > this.nodeLimit) { this.searchTruncated = true; return null; }
    const W = this.W, H = this.H;
    const pr = this.propagate(grid, init ?? null);
    if (pr !== 'ok') return null;
    if (this.countUnknown(grid) === 0) return grid;
    if (depth <= 2) {
      const pbr = this.probe(grid, 60, null, 1200);
      if (pbr !== 'ok') return null;
      if (this.countUnknown(grid) === 0) return grid;
    }
    if (distSoFar > D) return null;
    let best = null;
    const consider = (code) => {
      const L = code < H ? this.rowLines[code] : this.colLines[code - H];
      if (code < H) this.loadRow(grid, code); else this.loadCol(grid, code - H);
      const cnt = this.lineCount(L, 300);
      if (cnt <= 1) return;
      let disagree = 0, unk = 0;
      if (code < H) { for (let x = 0; x < W; x++) { const v = grid[code * W + x]; if (v === UNKNOWN) unk++; else if (v !== guide[code * W + x]) disagree++; } }
      else { const x = code - H; for (let y = 0; y < H; y++) { const v = grid[y * W + x]; if (v === UNKNOWN) unk++; else if (v !== guide[y * W + x]) disagree++; } }
      if (unk === 0) return;
      const score = cnt * (disagree > 0 ? 1 : 3);
      if (!best || score < best.score) best = { code, cnt, score };
    };
    for (let y = 0; y < H; y++) consider(y);
    for (let x = 0; x < W; x++) consider(H + x);
    if (!best) return null;
    const { code } = best;
    const L = code < H ? this.rowLines[code] : this.colLines[code - H];
    if (code < H) this.loadRow(grid, code); else this.loadCol(grid, code - H);
    const completions = this.enumerateLine(L, 300);
    const scored = completions.map((comp, ci) => {
      let ham = 0;
      if (code < H) { for (let x = 0; x < W; x++) if (comp[x] !== guide[code * W + x]) ham++; }
      else { for (let y = 0; y < H; y++) if (comp[y] !== guide[y * W + (code - H)]) ham++; }
      return { comp, ham, ci };
    });
    scored.sort((a, b) => a.ham - b.ham || a.ci - b.ci);
    for (const { comp, ham } of scored) {
      if (distSoFar + ham > D) continue;
      if (this.work > this.budget) return null;
      const g = Int8Array.from(grid);
      const initLines = [code];
      if (code < H) { for (let x = 0; x < W; x++) { if (g[code * W + x] === UNKNOWN) initLines.push(H + x); g[code * W + x] = comp[x]; } }
      else { const x = code - H; for (let y = 0; y < H; y++) { if (g[y * W + x] === UNKNOWN) initLines.push(y); g[y * W + x] = comp[y]; } }
      const res = this.searchLS2(g, depth + 1, initLines, guide, D, distSoFar + ham);
      if (res) return res;
    }
    return null;
  }

  // Placement-branching DFS: branch on the block with fewest feasible starts,
  // with placement-level probing (eliminate starts that contradict, harvest
  // intersection deductions in a loop). Falls back to line-completion
  // branching for tight lines and to search() at extreme depth.
  // guide: optional assignment for ordering starts by agreement.
  searchP(grid, depth, init, guide) {
    if (this.work > this.budget) return null;
    this.nodes = (this.nodes || 0) + 1;
    if (this.nodeLimit && this.nodes > this.nodeLimit) { this.searchTruncated = true; return null; }
    if (depth > 300) return this.search(grid, 0, init, null);
    const W = this.W, H = this.H;
    let pr = this.propagate(grid, init ?? null);
    if (pr !== 'ok') return null;
    if (this.countUnknown(grid) === 0) return grid;
    // Node loop: placement probing until no intersection progress.
    let best = null;
    for (let iter = 0; iter < 40; iter++) {
      best = null;
      const scanLine = (code) => {
        const L = code < H ? this.rowLines[code] : this.colLines[code - H];
        if (code < H) this.loadRow(grid, code); else this.loadCol(grid, code - H);
        if (!this.lineSolve(L)) return false;
        for (let b = 0; b < L.k; b++) {
          const starts = this.feasibleStarts(L, b);
          if (starts.length > 1 && (!best || starts.length < best.starts.length)) best = { code, b, starts };
          if (best && best.starts.length === 2) return true;
        }
        return true;
      };
      for (let y = 0; y < H; y++) { if (!scanLine(y)) return null; if (best && best.starts.length === 2) break; }
      if (!best || best.starts.length > 2) for (let x = 0; x < W; x++) { if (!scanLine(H + x)) return null; if (best && best.starts.length === 2) break; }
      if (!best) return null;
      if (best.starts.length > 20) break;
      const { code, b } = best;
      const L = code < H ? this.rowLines[code] : this.colLines[code - H];
      const len = L.clue[b];
      const survivors = [];
      let inter = null;
      for (const s of best.starts) {
        if (this.work > this.budget) return null;
        const g = Int8Array.from(grid);
        const initLines = [code];
        const setCell = (pos, v) => {
          if (code < H) { const idx = code * W + pos; if (g[idx] === UNKNOWN) { g[idx] = v; initLines.push(H + pos); } }
          else { const idx = pos * W + (code - H); if (g[idx] === UNKNOWN) { g[idx] = v; initLines.push(pos); } }
        };
        for (let i = s; i < s + len; i++) setCell(i, FILLED);
        if (s + len < L.n) setCell(s + len, EMPTY);
        if (s > 0) setCell(s - 1, EMPTY);
        const pr2 = this.propagate(g, initLines);
        if (pr2 === 'budget') return null;
        if (pr2 !== 'ok') continue;
        survivors.push({ s, g, initLines });
        if (!inter) inter = Int8Array.from(g);
        else for (let i = 0; i < inter.length; i++) if (inter[i] !== UNKNOWN && inter[i] !== g[i]) inter[i] = UNKNOWN;
      }
      if (survivors.length === 0) return null;
      if (survivors.length === 1) {
        grid.set(survivors[0].g);
        if (this.countUnknown(grid) === 0) return grid;
        continue;
      }
      let interChanged = false;
      const touched = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && inter[i] !== UNKNOWN) { grid[i] = inter[i]; interChanged = true; touched.push((i / W) | 0, H + (i % W)); }
      }
      if (!interChanged) { best = { code, b, starts: survivors.map((sv) => sv.s), survivors }; break; }
      pr = this.propagate(grid, touched);
      if (pr !== 'ok') return null;
      if (this.countUnknown(grid) === 0) return grid;
    }
    if (!best) return null;
    const { code, b } = best;
    const L = code < H ? this.rowLines[code] : this.colLines[code - H];
    const len = L.clue[b];
    // Tight line? Branch on whole-line completions instead.
    if (code < H) this.loadRow(grid, code); else this.loadCol(grid, code - H);
    const lineCnt = this.lineCount(L, 200);
    if (lineCnt > 1 && lineCnt <= 96) {
      if (code < H) this.loadRow(grid, code); else this.loadCol(grid, code - H);
      const completions = this.enumerateLine(L, 128);
      const scored = completions.map((comp, ci) => {
        let agree = 0;
        if (guide) {
          if (code < H) { for (let x = 0; x < W; x++) if (comp[x] === guide[code * W + x]) agree++; }
          else { for (let y = 0; y < H; y++) if (comp[y] === guide[y * W + (code - H)]) agree++; }
        }
        if (this.searchSeed) agree += this.rng() * 4;
        return { comp, agree, ci };
      });
      scored.sort((a, b2) => b2.agree - a.agree || a.ci - b2.ci);
      for (const { comp } of scored) {
        if (this.work > this.budget) return null;
        const g = Int8Array.from(grid);
        const initLines = [code];
        if (code < H) { for (let x = 0; x < W; x++) { if (g[code * W + x] === UNKNOWN) initLines.push(H + x); g[code * W + x] = comp[x]; } }
        else { const x = code - H; for (let y = 0; y < H; y++) { if (g[y * W + x] === UNKNOWN) initLines.push(y); g[y * W + x] = comp[y]; } }
        const res = this.searchP(g, depth + 1, initLines, guide);
        if (res) return res;
      }
      return null;
    }
    // Branch on block starts (reuse survivors when available).
    const starts = best.starts;
    const scored = starts.map((s) => {
      let agree = 0;
      if (guide) {
        for (let i = s; i < s + len; i++) {
          const idx = code < H ? code * W + i : i * W + (code - H);
          if (guide[idx] === FILLED) agree++;
        }
        if (s + len < L.n) { const idx = code < H ? code * W + s + len : (s + len) * W + (code - H); if (guide[idx] === EMPTY) agree++; }
      }
      if (this.searchSeed) agree += this.rng() * 3;
      return { s, agree };
    });
    scored.sort((a, b2) => b2.agree - a.agree || a.s - b2.s);
    for (const { s } of scored) {
      if (this.work > this.budget) return null;
      const sv = best.survivors ? best.survivors.find((v) => v.s === s) : null;
      let g, initLines;
      if (sv) { g = sv.g; initLines = sv.initLines; }
      else {
        g = Int8Array.from(grid);
        initLines = [code];
        const setCell = (pos, v) => {
          if (code < H) { const idx = code * W + pos; if (g[idx] === UNKNOWN) { g[idx] = v; initLines.push(H + pos); } }
          else { const idx = pos * W + (code - H); if (g[idx] === UNKNOWN) { g[idx] = v; initLines.push(pos); } }
        };
        for (let i = s; i < s + len; i++) setCell(i, FILLED);
        if (s + len < L.n) setCell(s + len, EMPTY);
        if (s > 0) setCell(s - 1, EMPTY);
      }
      const res = this.searchP(g, depth + 1, initLines, guide);
      if (res) return res;
    }
    return null;
  }


  // WalkSAT-style focused local search: pick an unsatisfied line, flip its
  // best cell (novelty + adaptive noise). Cheap flips via cached exact deltas.
  walkSat(fixedGrid, beliefs, seed, initA) {
    const W = this.W, H = this.H, cells = W * H;
    const rng = mulberry(seed);
    const A = new Int8Array(cells);
    const fixed = new Uint8Array(cells);
    for (let i = 0; i < cells; i++) {
      if (fixedGrid[i] !== UNKNOWN) { A[i] = fixedGrid[i]; fixed[i] = 1; }
      else if (initA) A[i] = initA[i];
      else A[i] = beliefs && beliefs[i] >= 0.5 ? FILLED : EMPTY;
    }
    const rowDelta = [], colDelta = [], rowCost = new Int16Array(H), colCost = new Int16Array(W);
    const loadAssignRow = (y) => { for (let x = 0; x < W; x++) { this.lineCells[x] = A[y * W + x]; this.fixedLine[x] = fixed[y * W + x]; } };
    const loadAssignCol = (x) => { for (let y = 0; y < H; y++) { this.lineCells[y] = A[y * W + x]; this.fixedLine[y] = fixed[y * W + x]; } };
    const recomputeAll = () => {
      let tot = 0;
      for (let y = 0; y < H; y++) { loadAssignRow(y); if (!rowDelta[y]) rowDelta[y] = new Int16Array(W); rowCost[y] = this.lineFlip(this.rowLines[y], rowDelta[y]); tot += rowCost[y]; }
      for (let x = 0; x < W; x++) { loadAssignCol(x); if (!colDelta[x]) colDelta[x] = new Int16Array(H); colCost[x] = this.lineFlip(this.colLines[x], colDelta[x]); tot += colCost[x]; }
      return tot;
    };
    let total = recomputeAll();
    let bestCost = total, bestA = Int8Array.from(A);
    const record = () => { if (this.lsBestCost === undefined || bestCost < this.lsBestCost) { this.lsBest = Int8Array.from(bestA); this.lsBestCost = bestCost; } };
    let lastFlip = -1, sinceImprove = 0, noise = 0.12, restarts = 0;
    const unsat = [];
    for (let flip = 0; ; flip++) {
      if (total === 0) { record(); return A; }
      if (this.work > this.budget) { record(); return null; }
      if (flip % 20000 === 0) this.lg('ws flip', flip, 'work', this.work, 'total', total, 'best', bestCost, 'noise', noise.toFixed(3));
      unsat.length = 0;
      for (let y = 0; y < H; y++) if (rowCost[y] > 0) unsat.push(y);
      for (let x = 0; x < W; x++) if (colCost[x] > 0) unsat.push(H + x);
      if (!unsat.length) { record(); return A; }
      const code = unsat[(rng() * unsat.length) | 0];
      // Candidate cells of this line with their exact deltas.
      let bestIdx = -1, bestDelta = Infinity, secondIdx = -1, secondDelta = Infinity;
      const candIdx = [];
      const consider = (idx) => {
        if (fixed[idx]) return;
        candIdx.push(idx);
        const d = rowDelta[(idx / W) | 0][idx % W] + colDelta[idx % W][(idx / W) | 0];
        if (d < bestDelta) { secondDelta = bestDelta; secondIdx = bestIdx; bestDelta = d; bestIdx = idx; }
        else if (d < secondDelta) { secondDelta = d; secondIdx = idx; }
      };
      if (code < H) { for (let x = 0; x < W; x++) consider(code * W + x); }
      else { const x = code - H; for (let y = 0; y < H; y++) consider(y * W + x); }
      if (!candIdx.length) continue;
      let pick;
      if (rng() < noise) pick = candIdx[(rng() * candIdx.length) | 0];
      else if (bestIdx === lastFlip && secondIdx >= 0 && rng() < 0.6) pick = secondIdx;
      else pick = bestIdx;
      const px = pick % W, py = (pick / W) | 0;
      A[pick] ^= 1;
      lastFlip = pick;
      const oldRC = rowCost[py], oldCC = colCost[px];
      loadAssignRow(py); rowCost[py] = this.lineFlip(this.rowLines[py], rowDelta[py]);
      loadAssignCol(px); colCost[px] = this.lineFlip(this.colLines[px], colDelta[px]);
      total += (rowCost[py] + colCost[px]) - (oldRC + oldCC);
      if (total < bestCost) { bestCost = total; bestA = Int8Array.from(A); sinceImprove = 0; noise = Math.max(0.05, noise * 0.98); }
      else {
        sinceImprove++;
        if (sinceImprove % 400 === 0) noise = Math.min(0.45, noise * 1.06);
      }
      if (sinceImprove > 25000) {
        restarts++;
        if (restarts % 3 === 0 && beliefs) {
          for (let i = 0; i < cells; i++) if (!fixed[i]) A[i] = rng() < beliefs[i] ? FILLED : EMPTY;
        } else {
          A.set(bestA);
          // Perturb inside unsatisfied lines.
          const pool = [];
          for (let y = 0; y < H; y++) if (rowCost[y] > 0) for (let x = 0; x < W; x++) if (!fixed[y * W + x]) pool.push(y * W + x);
          for (let x = 0; x < W; x++) if (colCost[x] > 0) for (let y = 0; y < H; y++) if (!fixed[y * W + x]) pool.push(y * W + x);
          const flips = 6 + ((rng() * 20) | 0);
          for (let p = 0; p < flips && pool.length; p++) A[pool[(rng() * pool.length) | 0]] ^= 1;
        }
        total = recomputeAll();
        if (total < bestCost) { bestCost = total; bestA = Int8Array.from(A); }
        sinceImprove = 0; noise = 0.12; lastFlip = -1;
      }
    }
  }



  // Exact close-out around a near-solution assignment. Freeze whole lines
  // (good lines first, best BP agreement first), propagating after each batch
  // and reverting any batch that contradicts. Then solve components with DFS;
  // a component proven unsatisfiable under the frozen assumptions branches on
  // flipping one suspect frozen cell (least BP agreement first).
  closeOut(assign, beliefs, nodeBudget) {
    const W = this.W, H = this.H, cells = W * H;
    const delta = new Int32Array(this.maxN);
    const rowCost = new Int16Array(H), colCost = new Int16Array(W);
    for (let y = 0; y < H; y++) { this.loadAssignRowFrom(assign, y); rowCost[y] = this.lineFlip(this.rowLines[y], delta); }
    for (let x = 0; x < W; x++) { this.loadAssignColFrom(assign, x); colCost[x] = this.lineFlip(this.colLines[x], delta); }
    const agreeOf = (i) => { const b = beliefs ? beliefs[i] : 0.5; return assign[i] === FILLED ? b : 1 - b; };
    const lineCellsOf = (code) => {
      const out = [];
      if (code < H) { for (let x = 0; x < W; x++) out.push(code * W + x); }
      else { const x = code - H; for (let y = 0; y < H; y++) out.push(y * W + x); }
      return out;
    };
    const lineCostOf = (code) => code < H ? rowCost[code] : colCost[code - H];
    const order = [];
    for (let c = 0; c < H + W; c++) {
      const cs = lineCellsOf(c);
      let s = 0; for (const i of cs) s += agreeOf(i);
      order.push([lineCostOf(c), s / cs.length, c]);
    }
    order.sort((a, b) => a[0] - b[0] || b[1] - a[1] || a[2] - b[2]);
    // fixedVal[i]: -1 free, else the frozen value (assign value, or flipped).
    const fixedVal = new Int8Array(cells).fill(-1);
    const buildGrid = () => {
      const g = new Int8Array(cells).fill(UNKNOWN);
      for (let i = 0; i < cells; i++) if (fixedVal[i] >= 0) g[i] = fixedVal[i];
      return g;
    };
    let g = buildGrid();
    if (this.propagate(g, null) !== 'ok') return null;
    for (const [, , code] of order) {
      if (this.work > this.budget) return null;
      const cs = lineCellsOf(code);
      const snapshot = Int8Array.from(g);
      const init = [code];
      const setCells = [];
      for (const i of cs) if (g[i] === UNKNOWN) { g[i] = assign[i]; setCells.push(i); init.push((i / W) | 0, H + (i % W)); }
      if (!setCells.length) continue;
      const pr = this.propagate(g, init);
      if (pr === 'ok') { for (const i of setCells) fixedVal[i] = assign[i]; }
      else if (pr === 'budget') return null;
      else g.set(snapshot);
    }
    this.lg('closeOut freezePass unk', this.countUnknown(g), 'work', this.work);
    const coSolve = (grid, flips) => {
      if (this.work > this.budget) return null;
      const comps = this.components(grid);
      comps.sort((a, b) => a.length - b.length);
      for (const comp of comps) {
        if (this.work > this.budget) return null;
        const compSet = new Set(comp);
        const lines = [];
        for (const i of comp) lines.push((i / W) | 0, H + (i % W));
        this.nodeLimit = (this.nodes || 0) + nodeBudget;
        let res = this.search(Int8Array.from(grid), 0, lines, compSet);
        let truncated = !!this.searchTruncated; this.nodeLimit = 0; this.searchTruncated = false;
        this.lg('coSolve flips', flips, 'comp', comp.length, 'res', !!res, 'trunc', truncated, 'work', this.work);
        if (this.work > this.budget) return null;
        if (!res && truncated) {
          for (const sd of [11, 22]) {
            if (this.work > this.budget) return null;
            this.searchSeed = sd; this.rng = mulberry(sd); this.nodeLimit = (this.nodes || 0) + nodeBudget;
            res = this.search(Int8Array.from(grid), 0, lines, compSet);
            truncated = !!this.searchTruncated; this.searchSeed = 0; this.nodeLimit = 0; this.searchTruncated = false;
            this.lg('coSolve restart', sd, 'comp', comp.length, 'res', !!res, 'trunc', truncated, 'work', this.work);
            if (res || !truncated) break;
          }
        }
        if (res) { for (const i of comp) grid[i] = res[i]; continue; }
        if (truncated) return null;
        // Proven unsatisfiable under current fixed values: branch on unfreezing
        // one suspect frozen cell (DFS then decides its value).
        if (flips >= 16) return null;
        const compRows = new Set(), compCols = new Set();
        for (const i of comp) { compRows.add((i / W) | 0); compCols.add(i % W); }
        const cc = this.probeContraCell;
        const suspects = [];
        for (let i = 0; i < cells; i++) {
          if (fixedVal[i] !== assign[i]) continue; // only still-frozen-to-assign cells
          const x = i % W, y = (i / W) | 0;
          if (!compRows.has(y) && !compCols.has(x)) continue;
          let score = agreeOf(i);
          if (cc >= 0 && (y === ((cc / W) | 0) || x === cc % W)) score -= 0.35;
          suspects.push([score, i]);
        }
        suspects.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
        this.lg('coSolve unsat comp', comp.length, 'suspects', suspects.length, 'contraCell', cc, 'flips', flips);
        for (const [, s] of suspects.slice(0, 12)) {
          if (this.work > this.budget) return null;
          const saved = fixedVal[s];
          fixedVal[s] = -1;
          const g2 = buildGrid();
          const pr = this.propagate(g2, null);
          if (pr === 'ok') {
            const r2 = coSolve(g2, flips + 1);
            if (r2) return r2;
          }
          fixedVal[s] = saved;
          if (pr === 'budget') return null;
        }
        return null;
      }
      return this.verify(grid) ? grid : null;
    };
    return coSolve(g, 0);
  }

  verify(grid) {
    const W = this.W, H = this.H;
    const check = (cells, clue) => {
      const got = []; let run = 0;
      for (const c of cells) { if (c === FILLED) run++; else if (run) { got.push(run); run = 0; } }
      if (run) got.push(run);
      if (got.length !== clue.length) return false;
      for (let i = 0; i < got.length; i++) if (got[i] !== clue[i]) return false;
      return true;
    };
    for (let y = 0; y < H; y++) { const row = []; for (let x = 0; x < W; x++) row.push(grid[y * W + x]); if (!check(row, this.rowLines[y].clue)) return false; }
    for (let x = 0; x < W; x++) { const col = []; for (let y = 0; y < H; y++) col.push(grid[y * W + x]); if (!check(col, this.colLines[x].clue)) return false; }
    return true;
  }

  solveV1(budgetCap, variant) {
    const cells = this.W * this.H;
    // Work budget in line solves, scaled by size (main may cap it for the whole set).
    const totalBudget = budgetCap ?? (30000 + cells * 160);
    this.budget = totalBudget;
    const done = (g) => g && this.countUnknown(g) === 0 && this.verify(g);
    const win = (g) => ({ grid: g, solved: true, work: this.work });
    const propGrid = new Int8Array(cells).fill(UNKNOWN);
    const propOk = this.propagate(propGrid, null) === 'ok';
    if (propOk && this.countUnknown(propGrid) === 0 && this.verify(propGrid)) return win(propGrid);
    const cap = (frac) => { this.budget = Math.max(this.work, Math.floor(totalBudget * frac)); };

    if (variant === 1) {
      // Retry ladder: local search first (different seed), then BP with strong damping.
      if (propOk) {
        cap(0.5);
        this.bpAlpha = 0.25;
        const beliefs = this.bpBeliefs(Int8Array.from(propGrid), 50);
        const ls = this.localSearch(propGrid, beliefs, 777001, this.seedAssignment);
        if (ls && this.verify(ls)) return win(ls);
      }
      cap(0.75);
      const bpRes = this.bpSolve(new Int8Array(cells).fill(UNKNOWN), 0.995, 0.25);
      if (done(bpRes)) return win(bpRes);
      if (this.bpPartial) {
        const r = this.search(Int8Array.from(this.bpPartial), 0, null);
        if (done(r)) return win(r);
      }
      if (propOk) {
        cap(1);
        this.rowMsg = null; this.colMsg = null;
        const beliefs = this.bpBeliefs(Int8Array.from(propGrid), 50);
        const ls = this.localSearch(propGrid, beliefs, 31337);
        if (ls && this.verify(ls)) return win(ls);
      }
      this.budget = this.work + 5000;
      const partialOut = new Int8Array(cells).fill(UNKNOWN);
      this.propagate(partialOut, null);
      return { grid: partialOut, solved: false, work: this.work };
    }

    // Attempt ladder with cumulative work caps (fractions of totalBudget).
    // 1) BP decimation, standard damping.
    cap(0.3);
    let bpRes = this.bpSolve(new Int8Array(cells).fill(UNKNOWN), 0.99, 0.5);
    if (done(bpRes)) return win(bpRes);
    let partial = this.bpPartial ? Int8Array.from(this.bpPartial) : null;
    let partialFix = this.fixBelief ? Float64Array.from(this.fixBelief) : null;

    // 2) DFS on the BP residual (with seeded restarts), then on the residual
    // with line-touching fixes dropped.
    if (partial) {
      cap(0.38);
      let r = this.search(Int8Array.from(partial), 0, null);
      if (done(r)) return win(r);
      for (const sd of [101, 202, 303, 404, 505]) {
        if (this.work >= this.budget) break;
        this.searchSeed = sd; this.rng = mulberry(sd); this.nodeLimit = (this.nodes || 0) + 300;
        r = this.search(Int8Array.from(partial), 0, null);
        this.searchSeed = 0; this.nodeLimit = 0;
        if (done(r)) return win(r);
      }
      const W = this.W, H = this.H;
      const rowUnk = new Uint8Array(H), colUnk = new Uint8Array(W);
      for (let i = 0; i < cells; i++) if (partial[i] === UNKNOWN) { rowUnk[(i / W) | 0] = 1; colUnk[i % W] = 1; }
      const g = new Int8Array(cells).fill(UNKNOWN);
      for (let i = 0; i < cells; i++) if (partialFix[i] > 0 && !rowUnk[(i / W) | 0] && !colUnk[i % W]) g[i] = partial[i];
      cap(0.43);
      const rU = this.search(g, 0, null);
      if (done(rU)) return win(rU);
      // BP-guided DFS on the residual: confident BP cells become branches.
      cap(0.5);
      this.nodeLimit = (this.nodes || 0) + 400;
      const rB = this.bpDfs(Int8Array.from(partial), 0, null);
      this.nodeLimit = 0;
      if (done(rB)) return win(rB);
    }

    // 3) Local search on the whole grid, seeded by BP beliefs.
    if (propOk) {
      cap(0.75);
      const beliefs = this.bpBeliefs(Int8Array.from(propGrid), 40);
      const ls = this.localSearch(propGrid, beliefs, 424242, this.seedAssignment);
      if (ls && this.verify(ls)) return win(ls);
      // Hybrid: DFS guided by the LS best assignment (values tried in LS order),
      // then DFS with confidently-agreeing LS cells frozen.
      if (this.lsBest && this.lsBestCost <= 80) {
        cap(0.95);
        this.guideGrid = this.lsBest;
        let r = this.search(Int8Array.from(propGrid), 0, null);
        if (done(r)) { this.guideGrid = null; return win(r); }
        for (const sd of [909, 111, 222]) {
          if (this.work >= this.budget) break;
          this.searchSeed = sd; this.rng = mulberry(sd); this.nodeLimit = (this.nodes || 0) + 80;
          r = this.search(Int8Array.from(propGrid), 0, null);
          this.searchSeed = 0; this.nodeLimit = 0;
          if (done(r)) { this.guideGrid = null; return win(r); }
        }
        this.guideGrid = null;
        cap(0.98);
        const W = this.W, H = this.H;
        const rowBad = new Uint8Array(H), colBad = new Uint8Array(W);
        const delta = new Int32Array(this.maxN);
        for (let y = 0; y < H; y++) { this.loadAssignRowFrom(this.lsBest, y); if (this.lineFlip(this.rowLines[y], delta) > 0) rowBad[y] = 1; }
        for (let x = 0; x < W; x++) { this.loadAssignColFrom(this.lsBest, x); if (this.lineFlip(this.colLines[x], delta) > 0) colBad[x] = 1; }
        const buildFrozen = (thrAgree) => {
          const g = Int8Array.from(propGrid);
          for (let i = 0; i < cells; i++) {
            const x = i % W, y = (i / W) | 0;
            if (g[i] !== UNKNOWN || rowBad[y] || colBad[x]) continue;
            // Freeze only where the LS assignment and the BP belief agree confidently.
            const b = beliefs ? beliefs[i] : 0.5;
            const agree = (this.lsBest[i] === FILLED && b >= thrAgree) || (this.lsBest[i] === EMPTY && b <= 1 - thrAgree);
            if (agree) g[i] = this.lsBest[i];
          }
          return g;
        };
        r = this.search(buildFrozen(0.85), 0, null);
        if (done(r)) return win(r);
        r = this.search(buildFrozen(0.99), 0, null);
        if (done(r)) return win(r);
        const g = buildFrozen(0.85);
        this.guideGrid = this.lsBest;
        for (const sd of [707, 808]) {
          if (this.work >= this.budget) break;
          this.searchSeed = sd; this.rng = mulberry(sd); this.nodeLimit = (this.nodes || 0) + 300;
          r = this.search(Int8Array.from(g), 0, null);
          this.searchSeed = 0; this.nodeLimit = 0;
          if (done(r)) return win(r);
        }
        this.guideGrid = null;
      }
    }

    // 3b) Local search locked to the BP residual (BP fixes held).
    if (partial) {
      cap(0.99);
      const beliefs = this.bpBeliefs(Int8Array.from(partial), 40);
      const ls = this.localSearch(partial, beliefs, 555001);
      if (ls && this.verify(ls)) return win(ls);
    }

    // 4) BP decimation with stronger damping (different fixed point), then DFS residual.
    cap(0.995);
    this.bpPartial = null;
    bpRes = this.bpSolve(new Int8Array(cells).fill(UNKNOWN), 0.99, 0.25);
    if (done(bpRes)) return win(bpRes);
    if (this.bpPartial) {
      const r = this.search(Int8Array.from(this.bpPartial), 0, null);
      if (done(r)) return win(r);
    }

    // 5) Local search again with another seed.
    if (propOk) {
      cap(1);
      this.rowMsg = null; this.colMsg = null;
      const beliefs = this.bpBeliefs(Int8Array.from(propGrid), 60);
      const ls = this.localSearch(propGrid, beliefs, 987654321);
      if (ls && this.verify(ls)) return win(ls);
    }

    // Fallback: best partial from plain propagation (unknowns become EMPTY at write time).
    this.budget = this.work + 5000;
    const partialOut = new Int8Array(cells).fill(UNKNOWN);
    this.propagate(partialOut, null);
    return { grid: partialOut, solved: false, work: this.work };
  }

  // Resumable stage machine: solveTo(capWork) advances stages while
  // this.work < capWork. Stage state persists across calls so main can
  // interleave puzzles by phase.
  initSolve() {
    this.stage = 0;
    this.bpVi = 0;
    this.partial = null; this.partialUnk = Infinity;
    this.beliefsCache = null;
    this.solvedGrid = null;
    this.lsBest = null; this.lsBestCost = Infinity;
    this.lsSeedIdx = 0;
    this.propGrid = new Int8Array(this.W * this.H).fill(UNKNOWN);
    this.budget = this.work + 10000;
    this.propOk = this.propagate(this.propGrid, null) === 'ok';
    this.lg('propUnk', this.countUnknown(this.propGrid), 'workAfterProp', this.work);
  }

  beliefs() {
    if (!this.beliefsCache) this.beliefsCache = this.bpBeliefs(Int8Array.from(this.propGrid), 40);
    return this.beliefsCache;
  }

  trySearchP(gridIn, guide, nodeBudget) {
    this.nodeLimit = (this.nodes || 0) + nodeBudget;
    let r = this.searchP(Int8Array.from(gridIn), 0, null, guide);
    const trunc = !!this.searchTruncated; this.nodeLimit = 0; this.searchTruncated = false;
    if (r && this.verify(r)) return r;
    if (trunc) {
      for (const sd of [7, 8]) {
        if (this.work >= this.budget) break;
        this.searchSeed = sd; this.rng = mulberry(sd); this.nodeLimit = (this.nodes || 0) + nodeBudget;
        r = this.searchP(Int8Array.from(gridIn), 0, null, guide);
        this.searchSeed = 0; this.nodeLimit = 0; this.searchTruncated = false;
        if (r && this.verify(r)) return r;
      }
    }
    return null;
  }

  trySearch(gridIn, nodeBudget) {
    this.nodeLimit = (this.nodes || 0) + nodeBudget;
    let r = this.search(Int8Array.from(gridIn), 0, null, null);
    const trunc = !!this.searchTruncated; this.nodeLimit = 0; this.searchTruncated = false;
    if (r && this.verify(r)) return r;
    if (trunc) {
      for (const sd of [11, 12]) {
        if (this.work >= this.budget) break;
        this.searchSeed = sd; this.rng = mulberry(sd); this.nodeLimit = (this.nodes || 0) + nodeBudget;
        r = this.search(Int8Array.from(gridIn), 0, null, null);
        this.searchSeed = 0; this.nodeLimit = 0; this.searchTruncated = false;
        if (r && this.verify(r)) return r;
      }
    }
    return null;
  }

  solveTo(capWork) {
    if (this.solvedGrid) return this.solvedGrid;
    this.budget = capWork;
    const cells = this.W * this.H, W = this.W, H = this.H;
    const win = (g) => { this.solvedGrid = g; return g; };
    const bpVariants = [[0.99, 0.5, 0], [0.9995, 0.5, 3], [0.98, 0.35, 13]];
    const chunkCap = (n) => Math.min(capWork, this.work + n);
    while (this.work < capWork) {
      // Stage A: BP variants (finite, resumable per variant).
      if (this.bpVi < bpVariants.length) {
        const [thr, alpha, seed] = bpVariants[this.bpVi];
        if (!this.bpCurPartial) {
          this.bpSeed = seed;
          const bpR = this.bpSolve(Int8Array.from(this.propGrid), thr, alpha);
          this.bpSeed = 0;
          this.lg('A bp v', this.bpVi + 1, 'work', this.work, 'unk', this.bpPartial ? this.countUnknown(this.bpPartial) : -1);
          if (bpR && this.verify(bpR)) return win(bpR);
          if (!this.bpPartial) { this.bpVi++; continue; }
          this.bpCurPartial = Int8Array.from(this.bpPartial);
          if (this.work >= capWork) continue;
        }
        const rawPartial = this.bpCurPartial;
        const rawFix = this.fixBelief ? Float64Array.from(this.fixBelief) : null;
        const pg = Int8Array.from(rawPartial);
        const pbr = this.probe(pg, 160, null, 6000);
        this.lg('A probe v', this.bpVi + 1, pbr, 'unk', this.countUnknown(pg), 'work', this.work);
        if (pbr === 'budget') continue;
        this.bpVi++; this.bpCurPartial = null;
        if (this.countUnknown(rawPartial) < this.partialUnk) { this.partialUnk = this.countUnknown(rawPartial); this.partial = Int8Array.from(rawPartial); this.partialFix = rawFix; }
        if (pbr === 'ok') {
          if (this.countUnknown(pg) === 0) { if (this.verify(pg)) return win(pg); continue; }
          this.budget = chunkCap(25000);
          let r = this.trySearch(pg, 900);
          this.budget = capWork;
          this.lg('A search v', this.bpVi, 'work', this.work, 'ok', !!r);
          if (r) return win(r);
          this.budget = chunkCap(25000);
          r = this.trySearchP(pg, null, 1400);
          this.budget = capWork;
          this.lg('A searchP v', this.bpVi, 'work', this.work, 'ok', !!r);
          if (r) return win(r);
        } else if (pbr === 'contra' && this.bpVi === 1) {
          // Dropped-fixes DFS: keep only fixes in lines complete in the raw
          // partial, then exact DFS with seeded restarts; then bpDfs.
          const rowUnk = new Uint8Array(H), colUnk = new Uint8Array(W);
          for (let i = 0; i < cells; i++) if (rawPartial[i] === UNKNOWN) { rowUnk[(i / W) | 0] = 1; colUnk[i % W] = 1; }
          const g = new Int8Array(cells).fill(UNKNOWN);
          for (let i = 0; i < cells; i++) if (rawFix && rawFix[i] > 0 && !rowUnk[(i / W) | 0] && !colUnk[i % W]) g[i] = rawPartial[i];
          this.budget = chunkCap(25000);
          const n0 = this.nodes || 0, w0 = this.work;
          let r = this.search(Int8Array.from(g), 0, null, null);
          this.lg('A droppedSearch v', this.bpVi, 'work', this.work, 'ok', !!r, 'nodes', (this.nodes || 0) - n0, 'dwork', this.work - w0, 'trunc', !!this.searchTruncated);
          if (r && this.verify(r)) return win(r);
          for (const sd of [101, 202, 303, 404, 505]) {
            if (this.work >= this.budget) break;
            this.searchSeed = sd; this.rng = mulberry(sd); this.nodeLimit = (this.nodes || 0) + 300;
            r = this.search(Int8Array.from(g), 0, null, null);
            this.searchSeed = 0; this.nodeLimit = 0; this.searchTruncated = false;
            if (r && this.verify(r)) return win(r);
          }
          this.budget = chunkCap(80000);
          this.rowMsg = null; this.colMsg = null;
          this.nodeLimit = (this.nodes || 0) + 1500;
          r = this.bpDfs(Int8Array.from(rawPartial), 0, null);
          this.nodeLimit = 0; this.searchTruncated = false;
          this.budget = capWork;
          this.lg('A bpDfs v', this.bpVi, 'work', this.work, 'ok', !!r);
          if (r && this.verify(r)) return win(r);
        }
        continue;
      }
      // Cycle B-E with bounded chunks.
      const cyc = this.cycIdx || 0;
      const step = cyc % 5;
      this.cycIdx = cyc + 1;
      if (step === 0) {
        // B: bpDfs chunk with seed cycle.
        this.bpSeed = cyc === 0 ? 0 : 100 + ((cyc / 4) | 0);
        this.budget = chunkCap(120000);
        const r = this.bpDfs(Int8Array.from(this.propGrid), 0);
        this.budget = capWork; this.bpSeed = 0;
        this.lg('B bpDfs seed', this.bpSeed, 'work', this.work, 'ok', !!r);
        if (r && this.verify(r)) return win(r);
        continue;
      }
      if (step === 1) {
        // C: LS multi-seed chunks + close-out + frozen DFS + guided searchP.
        if (this.propOk) {
          const beliefs = this.beliefs();
          let initA = this.lsBest || null;
          if (!initA && this.partial && beliefs) {
            initA = new Int8Array(cells);
            for (let i = 0; i < cells; i++) initA[i] = this.partial[i] !== UNKNOWN ? this.partial[i] : beliefs[i] >= 0.5 ? FILLED : EMPTY;
          }
          for (let sIdx = 0; sIdx < 3 && this.work < capWork; sIdx++) {
            this.budget = chunkCap(45000);
            const ls = this.localSearch(this.propGrid, beliefs, 424242 + this.lsSeedIdx * 777, initA);
            this.budget = capWork;
            this.lsSeedIdx++;
            this.lg('C ls work', this.work, 'lsBestCost', this.lsBestCost);
            if (ls && this.verify(ls)) return win(ls);
            initA = this.lsBest;
            if (this.lsBestCost <= 2) break;
          }
          if (this.lsBest && this.lsBestCost <= 100 && this.work < capWork) {
            this.budget = chunkCap(40000);
            const co = this.closeOut(this.lsBest, beliefs, 600);
            this.budget = capWork;
            this.lg('C closeOut work', this.work, 'ok', !!co);
            if (co && this.verify(co)) return win(co);
            this.budget = chunkCap(80000);
            this.nodeLimit = (this.nodes || 0) + 3000;
            const rLS = this.searchLS2(Int8Array.from(this.propGrid), 0, null, this.lsBest, this.lsBestCost + 32, 0);
            this.nodeLimit = 0; this.searchTruncated = false;
            this.budget = capWork;
            this.lg('C searchLS2 work', this.work, 'ok', !!rLS);
            if (rLS && this.verify(rLS)) return win(rLS);
            // Frozen DFS: freeze cells where LS and BP belief agree confidently
            // outside bad lines, then exact DFS guided by the LS assignment.
            const rowBad = new Uint8Array(H), colBad = new Uint8Array(W);
            const delta = new Int32Array(this.maxN);
            for (let y = 0; y < H; y++) { this.loadAssignRowFrom(this.lsBest, y); if (this.lineFlip(this.rowLines[y], delta) > 0) rowBad[y] = 1; }
            for (let x = 0; x < W; x++) { this.loadAssignColFrom(this.lsBest, x); if (this.lineFlip(this.colLines[x], delta) > 0) colBad[x] = 1; }
            const buildFrozen = (thrAgree) => {
              const g = Int8Array.from(this.propGrid);
              for (let i = 0; i < cells; i++) {
                const x = i % W, y = (i / W) | 0;
                if (g[i] !== UNKNOWN || rowBad[y] || colBad[x]) continue;
                const b = beliefs ? beliefs[i] : 0.5;
                const agree = (this.lsBest[i] === FILLED && b >= thrAgree) || (this.lsBest[i] === EMPTY && b <= 1 - thrAgree);
                if (agree) g[i] = this.lsBest[i];
              }
              return g;
            };
            this.guideGrid = this.lsBest;
            for (const thrA of [0.85, 0.99]) {
              if (this.work >= capWork) break;
              this.budget = chunkCap(40000);
              this.nodeLimit = (this.nodes || 0) + 1200;
              const r = this.search(buildFrozen(thrA), 0, null, null);
              this.nodeLimit = 0; this.searchTruncated = false;
              this.budget = capWork;
              this.lg('C frozenDFS thr', thrA, 'work', this.work, 'ok', !!r);
              if (r && this.verify(r)) { this.guideGrid = null; return win(r); }
            }
            this.guideGrid = null;
            this.budget = chunkCap(60000);
            const r = this.trySearchP(this.propGrid, this.lsBest, 2500);
            this.budget = capWork;
            this.lg('C searchP work', this.work, 'ok', !!r);
            if (r) return win(r);
          }
        }
        continue;
      }
      if (step === 2) {
        // D: placement DFS chunk, guide = lsBest.
        const sd = 41 + (((cyc / 4) | 0) % 8);
        this.budget = chunkCap(60000);
        const r = this.trySearchP(this.propGrid, this.lsBest || null, 2500);
        this.budget = capWork;
        this.lg('D searchP work', this.work, 'ok', !!r);
        if (r) return win(r);
        continue;
      }
      if (step === 4) {
        // F: WalkSAT chunk + close-out on improvement.
        if (this.propOk) {
          const beliefs = this.beliefs();
          this.budget = chunkCap(50000);
          const ws = this.walkSat(this.propGrid, beliefs, 987654 + this.lsSeedIdx * 131, this.lsBest);
          this.budget = capWork;
          this.lg('F ws work', this.work, 'lsBestCost', this.lsBestCost);
          if (ws && this.verify(ws)) return win(ws);
          if (this.lsBest && this.lsBestCost <= 100 && this.work < capWork) {
            this.budget = chunkCap(40000);
            const co = this.closeOut(this.lsBest, beliefs, 600);
            this.budget = capWork;
            this.lg('F closeOut work', this.work, 'ok', !!co);
            if (co && this.verify(co)) return win(co);
          }
        }
        continue;
      }
      // E: contra-line repair + DFS chunk (once per cycle).
      if (this.partial) {
        const fixedSet = new Map();
        for (let i = 0; i < cells; i++) if (this.partial[i] !== UNKNOWN && this.propGrid[i] === UNKNOWN) fixedSet.set(i, this.partial[i]);
        this.budget = chunkCap(25000);
        for (let iter = 0; iter < 16; iter++) {
          if (this.work >= this.budget) break;
          const g = Int8Array.from(this.propGrid);
          for (const [i, v] of fixedSet) g[i] = v;
          const pr = this.propagate(g, null);
          if (pr === 'budget') break;
          if (pr !== 'ok') {
            const code = this.propContraLine ?? 0;
            let dropped = 0;
            for (const i of [...fixedSet.keys()]) {
              const inLine = code < H ? ((i / W) | 0) === code : i % W === code - H;
              if (inLine) { fixedSet.delete(i); dropped++; }
            }
            if (!dropped) break;
            continue;
          }
          if (this.countUnknown(g) === 0) { if (this.verify(g)) return win(g); break; }
          const pbr = this.probe(g, 200, null, 8000);
          this.lg('E repair iter', iter, 'probe', pbr, 'unk', this.countUnknown(g), 'fixed', fixedSet.size, 'work', this.work);
          if (pbr === 'ok') {
            let r = this.trySearch(g, 1200);
            if (r) return win(r);
            r = this.trySearchP(g, this.lsBest || null, 1800);
            this.lg('E searchP work', this.work, 'ok', !!r);
            if (r) return win(r);
            break;
          }
          if (pbr !== 'contra') break;
          const cc = this.probeContraCell;
          if (cc < 0) break;
          const cx = cc % W, cy = (cc / W) | 0;
          let dropped = 0;
          for (const i of [...fixedSet.keys()]) {
            if (((i / W) | 0) === cy || i % W === cx) { fixedSet.delete(i); dropped++; }
          }
          if (!dropped) break;
        }
        this.budget = capWork;
      }
    }
    return null;
  }

  fallbackGrid() {
    this.budget = this.work + 5000;
    const g = new Int8Array(this.W * this.H).fill(UNKNOWN);
    this.propagate(g, null);
    for (let i = 0; i < g.length; i++) {
      if (g[i] === UNKNOWN) g[i] = this.lsBest ? this.lsBest[i] : this.beliefsCache ? (this.beliefsCache[i] >= 0.5 ? FILLED : EMPTY) : EMPTY;
    }
    return g;
  }
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// One work budget for the whole set, split by puzzle size; leftovers fund a retry pass.
function lg(...a) {}
const entries = [];
for (const id of readdirSync(I).sort()) {
  const entry = { id, width: 0, height: 0, puzzle: null, outGrid: null, solved: false, work: 0, solver: null };
  try {
    entry.puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    entry.width = entry.puzzle.width; entry.height = entry.puzzle.height;
  } catch (e) {
    entry.error = String(e && e.message || e);
    try {
      const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').split('\n');
      const f = (lines[0] || '').trim().split(/\s+/).map(Number);
      entry.width = f[0] || 0; entry.height = f[1] || 0;
    } catch {}
  }
  entries.push(entry);
}
const totalCells = entries.reduce((a, e) => a + Math.max(1, e.width * e.height), 0);
// Phase V1: replicate the v1 allocation exactly (first pass by cell share,
// then retry variants with leftover pools), on a 480k work budget.
let remaining = 480000;
const runV1 = (entry, budget, variant) => {
  const solver = new Solver(entry.puzzle);
  solver.seedAssignment = entry.seedAssignment || null;
  const { grid, solved, work } = solver.solveV1(budget, variant);
  entry.outGrid = grid; entry.solved = solved; entry.work += work;
  if (solver.lsBest && (!entry.seedCost || solver.lsBestCost < entry.seedCost)) { entry.seedAssignment = solver.lsBest; entry.seedCost = solver.lsBestCost; }
  remaining -= work;
  lg('v1', entry.id, 'variant', variant, 'budget', budget, 'work', work, 'solved', solved, 'remaining', remaining);
};
for (const entry of entries) {
  if (!entry.puzzle) continue;
  const share = Math.floor(480000 * Math.max(1, entry.width * entry.height) / totalCells);
  const budget = Math.max(25000, Math.min(30000 + entry.width * entry.height * 160, share));
  try { runV1(entry, budget, 0); } catch (e) { entry.error = String(e && e.message || e); }
}
for (const variant of [0, 1, 0]) {
  const unsolved = entries.filter((e) => e.puzzle && !e.solved);
  if (!unsolved.length || remaining <= 20000) break;
  const unCells = unsolved.reduce((a, e) => a + Math.max(1, e.width * e.height), 0);
  const pool = variant === 0 ? Math.floor(remaining * 0.55) : remaining;
  for (const entry of unsolved) {
    if (remaining <= 10000) break;
    const budget = Math.max(20000, Math.floor(pool * Math.max(1, entry.width * entry.height) / unCells));
    try { runV1(entry, budget, variant); } catch (e) { entry.error = String(e && e.message || e); }
  }
}
// Phase V2: cycle machine on whatever V1 left unsolved, funded by V1
// leftovers plus an extra pool.
let pool2 = remaining + 150000;
const unsolved2 = entries.filter((e) => e.puzzle && !e.solved);
for (const entry of unsolved2) {
  const s = new Solver(entry.puzzle);
  s.work = 0; s.budget = 0; s.nodes = 0;
  s.initSolve();
  if (entry.seedAssignment) { s.lsBest = entry.seedAssignment; s.lsBestCost = entry.seedCost || Infinity; }
  entry.solver2 = s;
}
for (let pass = 0; pass < 3 && pool2 > 5000; pass++) {
  const unsolved = entries.filter((e) => e.puzzle && !e.solved);
  if (!unsolved.length) break;
  const unWgt = unsolved.reduce((a, e) => a + Math.pow(Math.max(1, e.width * e.height), 1.4), 0);
  const pool = pass === 2 ? pool2 : Math.floor(pool2 * 0.55);
  for (const entry of unsolved) {
    if (pool2 <= 2000) break;
    const s = entry.solver2;
    const grant = Math.max(12000, Math.floor(pool * Math.pow(Math.max(1, entry.width * entry.height), 1.4) / unWgt));
    const before = s.work;
    try {
      const r = s.solveTo(s.work + grant);
      if (r) { entry.outGrid = r; entry.solved = true; }
    } catch (e) { entry.error = String(e && e.message || e); }
    entry.work += s.work - before;
    pool2 -= s.work - before;
    lg('v2 pass', pass, entry.id, 'grant', grant, 'used', s.work - before, 'solved', entry.solved, 'pool2', pool2);
  }
}
for (const entry of entries) {
  if (entry.puzzle && !entry.solved && entry.solver2) {
    try { entry.outGrid = entry.solver2.fallbackGrid(); } catch (e) { entry.error = String(e && e.message || e); }
  }
}
for (const entry of entries) {
  const { id, width, height } = entry;
  const outGrid = entry.outGrid ?? new Int8Array(Math.max(0, width * height)).fill(EMPTY);
  const rows = [];
  for (let y = 0; y < height; y++) {
    let s = '';
    for (let x = 0; x < width; x++) s += outGrid[y * width + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
