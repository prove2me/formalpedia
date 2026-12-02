-- Prove2me | solution 1 for AesGcmPlain.D192.tc_start_pd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:54:19.924045+00:00
-- url     : https://prove2.me/submissions/9dc3042c-6e95-42f0-adb6-4f3fd5aa8f55

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.List.Induction
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_cb.hex_7b.Def_PlnD000
import Theorems.hex_f4.hex_4a.Thm_AesGcmAllFw_add_add_ofNat_pd
import Theorems.hex_4a.hex_33.Thm_AesGcmAllFw_hi_append_pd
import Theorems.hex_d4.hex_4d.Thm_AesGcmAllFw_hi_lo_self_pd
import Theorems.hex_c7.hex_30.Thm_AesGcmAllFw_lo_append_pd
import Theorems.hex_af.hex_b9.Thm_AesGcmPlain_D192_out_blk_pd

section
-- module Solutions.AesGcmDebianAllPlainD.Lanes
attribute [-simp] _root_.AesGcmPlain.shlS_vregs _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Lane algebra of the plain kernels' GHASH (after `AesGcmDebianAllKdec/TRunLem.lean`)

The 64-bit halves of `pmull`/`pmull2` operands, `ext #8`, `dup d, v.d[1]`, `ins`, `eor .8b`,
and the reduction constant `0xc2 << 56` produced by `movi v8.8b, #0xc2; shl d8, d8, #56`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmPlain

open Arm64 AesGcmAllFw AesGcmKdec

theorem lo_x (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [lo, hi']
theorem hi_x (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'; simp [hi, hi']

theorem eq_of_lo_hi {x y : BitVec 128} (h1 : lo x = lo y) (h2 : hi x = hi y) : x = y := by
  rw [← hi_lo_self_pd x, ← hi_lo_self_pd y, h1, h2]

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.Fw.Mem
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmAllFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

/-! ## Reading -/

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

/-- Byte `j` of a `read128` is the memory byte at `a + j`. -/
theorem read128_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 16) :
    (m.read128 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read128]
  by_cases h : j < 8
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 a).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [show 8 * j + i < 64 by omega]
    rw [this, read64_byte m a j h]
  · have : (m.read64 (a + 8#64) ++ m.read64 a).extractLsb' (8 * j) 8 =
        (m.read64 (a + 8#64)).extractLsb' (8 * (j - 8)) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      rw [show 8 * j + i - 64 = 8 * (j - 8) + i by omega]
      simp [show ¬ 8 * j + i < 64 by omega]
    rw [this, read64_byte m (a + 8#64) (j - 8) (by omega),
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat_pd,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat_pd]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmAllFw
end

section
-- module Solutions.AesGcmDebianAllPlainD.PEnds
/-! # The ends of the plain kernels: entry branch, prologue, epilogue

All six `aes_gcm_{enc,dec}_*_kernel` functions share
* `+0x0 bti c; +0x4 cbz x1, …` (`reach_entry`);
* the prologue `+0x8 … +0x28` (nine words, `prologue_run`): `stp x19, x20, [sp, #-0x70]!`,
  `mov x16, x4`, `mov x8, x5`, `stp x21, x22 / x23, x24` at `sp + 0x10 / 0x20`, and
  `stp d8 … d15` at `sp + 0x30 … 0x60`;
* the epilogue (eight words, `reach_epilogue`): `ldp x21, x22 / x23, x24`, `ldp d8 … d15`,
  `ldp x19, x20, [sp], #0x70`, `ret`.

The frame is the 112 bytes below the entry `sp`; byte `8 j` of it holds saved register `j`
(`savedVal`: `x19 … x24`, then the low halves of `v8 … v15`). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw

/-! ## Stores keep the anonymous bit and never set `lazyFree` -/

/-! ## Bytes -/

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]


/-! ## Entry -/

/-! ## Prologue -/

/-! ## Epilogue -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.PBase
attribute [-simp] _root_.AesGcmPort.gread_write_ne _root_.AesGcmPort.gread_write_same _root_.AesGcmPort.vread_write_ne _root_.AesGcmPort.vread_write_same
/-! # Generic memory, table and key facts for the plain kernels (from Kdec `LoopMem`/`LoopMath`) -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

/-! ## Stores -/

/-! ## Reads -/

theorem ext_bytes16 (v w : BitVec 128)
    (h : ∀ j, j < 16 → v.extractLsb' (8 * j) 8 = w.extractLsb' (8 * j) 8) : v = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have := congrArg (fun b => b.getLsbD (i % 8)) (h (i / 8) (by omega))
  simpa [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
    -BitVec.getLsbD_eq_getElem] using this

theorem read128_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read128 a = m.read128 a :=
  ext_bytes16 _ _ fun j hj => by
    rw [read128_byte _ _ _ hj, read128_byte _ _ _ hj, read8_cells (h j hj)]

/-- A 128-bit read of bytes known to be `(bs.drop off).take 16`. -/
theorem leBytes_read128 {m m' : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length)
    (hc : ∀ j, j < 16 → m'.cells (a + BitVec.ofNat 64 (off + j)) = m.cells (a + BitVec.ofNat 64 (off + j))) :
    leBytes 16 (m'.read128 (a + BitVec.ofNat 64 off)) = (bs.drop off).take 16 := by
  rw [read128_congr (m := m) (fun j hj => by rw [add_add_ofNat_pd]; exact hc j hj)]
  apply List.ext_getElem
  · simp [leBytes]; omega
  · intro j h1 h2
    have hj : j < 16 := by simpa [leBytes] using h1
    rw [leBytes_getElem, read128_of h off hn j hj]
    simp

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.PInv
/-! # The run's ghost data and memory invariant, shared by the plain kernels (enc and dec, any key)

`LG`: the ghost of one call (buffers, key, message, `H`, `Xi`, `ivec`, the `ivec` register `c0`,
the registers `r0` and `sp0` the loop keeps). `Layout g m0`: what is known of the memory `m0`
before the run. `MemAt g m0 m k`: `m` differs from `m0` only in the first `k` output blocks, which
hold the output. `LG.acc g enc j`: GHASH over the first `j` ciphertext blocks (the output `y` when
encrypting, the input `x` when decrypting). -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmPlain

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197

section
variable {g : LG} {m0 : Memory}

/-- The input blocks from `k` on are still those of the message. -/
theorem in_block (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k) (j : Nat)
    (hk : k ≤ j) (hj : j < g.N) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j))) = (g.x.drop (16 * j)).take 16 := by
  have hb := L.bound
  refine leBytes_read128 L.inR (16 * j) (by rw [L.xLen]; omega) fun t ht => ?_
  refine M.frame _ fun i hi' e => ?_
  have := L.sep (16 * j + t) i (by omega) (by omega) e
  omega

/-! ## Reads after the output stores of the interleaved loops -/

end

end AesGcmPlain
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.Mid
/-! # The dec-192 kernel from the head's branch (`+0x23c`) to the loop or the last batch

`HdOut`: the state at the head's branch, the AES states of counter blocks `0 … 3` (before the last
round key) in `v0 … v3`, nothing written. `fb_step`: the first batch (`+0x240 … +0x2c0`) when
`B4 ≥ 1`: it loads blocks `0 … 3`, writes blocks `0`, `1` and leaves `At … 4`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem hregs_congr {H : BitVec 128} {v w : BitVec 5 → BitVec 128}
    (e : ∀ j : Nat, 12 ≤ j → j ≤ 17 → w (BitVec.ofNat 5 j) = v (BitVec.ofNat 5 j)) (h : HRegs H v) :
    HRegs H w :=
  ⟨(e 12 (by omega) (by omega)).trans h.h1, (e 13 (by omega) (by omega)).trans h.h2,
    (e 14 (by omega) (by omega)).trans h.h3, (e 15 (by omega) (by omega)).trans h.h4,
    (e 16 (by omega) (by omega)).trans h.m12, (e 17 (by omega) (by omega)).trans h.m34⟩

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.Tail
/-! # The tail of the dec-192 kernel: invariant between its segments

`TC k m`: `m ∈ {1,…,4}` tail blocks still to be stored (the `k` blocks before the tail written
and hashed), at the segment hashing ciphertext block `N - m` (`C3`, `C2`, `C1` or `F1`, text
25608, 25672, 25744, 25820): that ciphertext block raw in `v5`, its plaintext pending in `x7:x6`
(stored by the segment), the AES states of the later blocks in `v(4 - m + i)`, `v8` the
accumulator for the first tail block (else `0`), the Karatsuba sums of the tail blocks before it
in `v9`, `v10`, `v11`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem keptT_sub : ∀ r ∈ keptT, r ∈ keptR := by decide

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem hl_self (g : LG) (k : Nat) : hl g k k = [] := by simp [hl, xorHead]

/-- The two halves of a block, each XORed with a word. -/
theorem pair_x (v : BitVec 128) (a b : BitVec 64) :
    (hi v ^^^ a) ++ (lo v ^^^ b) = v ^^^ (a ++ b) := by
  apply eq_of_lo_hi
  · rw [lo_append_pd, lo_x, lo_append_pd]
  · rw [hi_append_pd, hi_x, hi_append_pd]

end

end AesGcmPlain.D192
end

section
-- module Solutions.AesGcmDebianAllPlainD.D192.TailRun
/-! # The tail of the dec-192 kernel (`+0x7b4 … +0x9ac`): from `TailIn k` to the epilogue

`T0` loads ciphertext block `k` and decrypts it into `x7:x6`; the `T` cascade (`b.gt` after
`cmp x5, #48/#32/#16`, `x5 = 16 (N - k)`) enters `C3`, `C2`, `C1` or `F1` with `N - k` blocks to go
(`TC k (N - k)`); each `C` stores the pending plaintext, hashes the ciphertext block in `v5` and
loads and decrypts the next; `F1`, `shl`, `F2` hash the last block, store its plaintext, the
counter word and `Xi`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmPlain.D192

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 Arm64.Obj AesGcmAllFw AesGcmGh Sp80038D Fips197 AesGcmKdec AesGcmPlain

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.Memory.read64 Arm64.polyMul

theorem keptT_t : ∀ r ∈ keptT,
    BitVec.ofNat 5 r ∉ ([0#5, 5#5, 6#5, 7#5, 12#5] : List (BitVec 5)) := by decide

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The tail's entry (`T0` and the `T`-cascade) in the abstract: from `TailIn k` to `TC k r`. -/
theorem tc_start_pd_oai (L : Layout g m0) (h10 : g.nr = 12) {s u : State} {k r : Nat}
    (I : TailIn pl ex g m0 k s) (hr : g.N - k = r)
    (hpc : u.pc = pl.base + BitVec.ofNat 64 (tcPc r)) (hrun : u.status = .Running)
    (hCL : (P pl ex).CodeLoaded u.mem) (hal : u.spAligned = true) (hsp : u.sp = s.sp)
    (hx0 : u.regs.regs 0#5 = s.regs.regs 0#5 + 16#64) (hx2 : u.regs.regs 2#5 = s.regs.regs 2#5)
    (hx12 : u.regs.regs 12#5 = cnt (hi g.c0) g.N)
    (hxk : ∀ q, q ∉ [0#5, 5#5, 6#5, 7#5, 12#5] → u.regs.regs q = s.regs.regs q)
    (hv5 : u.vregs.regs 5#5 = s.mem.read128 (s.regs.regs 0#5))
    (hx6 : u.regs.regs 6#5 = lo (s.mem.read128 (s.regs.regs 0#5) ^^^ s.vregs.regs 0#5) ^^^
      s.regs.regs 13#5)
    (hx7 : u.regs.regs 7#5 = hi (s.mem.read128 (s.regs.regs 0#5) ^^^ s.vregs.regs 0#5) ^^^
      s.regs.regs 14#5)
    (haes : ∀ i, 1 ≤ i → i < r →
      u.vregs.regs (BitVec.ofNat 5 (4 - r + i)) = s.vregs.regs (BitVec.ofNat 5 i))
    (hv8 : u.vregs.regs 8#5 = swap64 (s.vregs.regs 11#5))
    (hH : ∀ q : BitVec 5, 12 ≤ q.toNat → q.toNat ≤ 17 → u.vregs.regs q = s.vregs.regs q)
    (hacc : r ≠ 4 → u.vregs.regs 9#5 = 0 ∧ u.vregs.regs 10#5 = 0 ∧ u.vregs.regs 11#5 = 0)
    (hmem : u.mem = s.mem) : TC pl ex g m0 k r u := by
  have hb := L.bound
  have kN := I.kN
  have Nk := I.Nk
  have ek : kx s = Kv g m0 12 := by
    unfold kx
    rw [show (14#5 : BitVec 5) = BitVec.ofNat 5 14 from rfl,
      show (13#5 : BitVec 5) = BitVec.ofNat 5 13 from rfl, I.xk 14 (by decide),
      I.xk 13 (by decide)]
    exact I.r1314
  have hk : g.N - r = k := by omega
  have hin : leBytes 16 (s.mem.read128 (s.regs.regs 0#5)) = xb g k := by
    rw [I.x0]; exact in_block L I.mem k (le_refl _) kN
  refine
    { pc := hpc, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp, x0 := ?_, x2 := ?_,
      xk := ?_, r1314 := I.r1314, x12 := hx12, h := ?_, ct := ?_, pt := ?_, aes := ?_, v8 := ?_,
      acc := ?_, kN := kN, Nk := Nk, m1 := by omega, km := by omega,
      mem := by rw [hmem, hk]; exact I.mem }
  · rw [hx0, I.x0, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat_pd,
      show 16 * k + 16 = 16 * (g.N - r + 1) by omega]
  · rw [hx2, I.x2, hk]
  · intro q hq
    rw [hxk _ (keptT_t q hq)]; exact I.xk q (keptT_sub q hq)
  · exact hregs_congr (fun j h1 h2 => hH _ (by rw [BitVec.toNat_ofNat]; omega)
      (by rw [BitVec.toNat_ofNat]; omega)) I.hregs
  · rw [hv5, hk]; exact hin
  · have a0 : s.vregs.regs 0#5 = aesPre 12 (Kv g m0) (ctrW g.c0 k) := I.aes 0 (by decide)
    rw [hx6, hx7, pair_x]
    show leBytes 16 (_ ^^^ kx s) = _
    rw [ek, a0, hk]
    exact out_blk_pd L h10 _ k kN hin
  · intro i h1 h2
    rw [haes i h1 h2, I.aes i (by omega), hk]
  · rw [hv8, I.v11, if_pos hk]
  · intro h4
    obtain ⟨a9, a10, a11⟩ := hacc h4
    rw [hk, hl_self]
    exact ⟨a9, a10, a11⟩

end

/-! ## The last block -/

end AesGcmPlain.D192
end

theorem solution : type_of% @AesGcmPlain.D192.tc_start_pd_oai := @AesGcmPlain.D192.tc_start_pd_oai
