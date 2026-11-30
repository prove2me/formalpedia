-- Prove2me | solution 1 for AesGcmKdw.tstart_step
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T18:58:10.80653+00:00
-- url     : https://prove2.me/submissions/dca79576-e446-455c-bff5-cdbf84f2a505

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_9c.hex_3c.Def_KdwB000
import Theorems.hex_b8.hex_9b.Thm_AesGcmFw_Reach_done
import Theorems.hex_2c.hex_60.Thm_AesGcmFw_add_add_ofNat
import Theorems.hex_4e.hex_3b.Thm_AesGcmFw_canRead_slice
import Theorems.hex_98.hex_11.Thm_AesGcmKdw_TStartSeg_agree
import Theorems.hex_fa.hex_c1.Thm_AesGcmKdw_TStartSeg_out_flags
import Theorems.hex_0f.hex_07.Thm_AesGcmKdw_TStartSeg_out_mem
import Theorems.hex_5e.hex_ff.Thm_AesGcmKdw_TStartSeg_out_v1
import Theorems.hex_2d.hex_71.Thm_AesGcmKdw_TStartSeg_out_v12
import Theorems.hex_b4.hex_be.Thm_AesGcmKdw_TStartSeg_out_v16
import Theorems.hex_05.hex_b1.Thm_AesGcmKdw_TStartSeg_out_v2
import Theorems.hex_1a.hex_73.Thm_AesGcmKdw_TStartSeg_out_v20
import Theorems.hex_dd.hex_84.Thm_AesGcmKdw_TStartSeg_out_v21
import Theorems.hex_9e.hex_7e.Thm_AesGcmKdw_TStartSeg_out_v22
import Theorems.hex_3a.hex_99.Thm_AesGcmKdw_TStartSeg_out_v23
import Theorems.hex_72.hex_05.Thm_AesGcmKdw_TStartSeg_out_v24
import Theorems.hex_1f.hex_e8.Thm_AesGcmKdw_TStartSeg_out_v25
import Theorems.hex_6d.hex_df.Thm_AesGcmKdw_TStartSeg_out_v29
import Theorems.hex_96.hex_41.Thm_AesGcmKdw_TStartSeg_out_v3
import Theorems.hex_03.hex_37.Thm_AesGcmKdw_TStartSeg_out_v30
import Theorems.hex_aa.hex_02.Thm_AesGcmKdw_TStartSeg_out_v31
import Theorems.hex_3b.hex_5e.Thm_AesGcmKdw_TStartSeg_out_v4
import Theorems.hex_c2.hex_b9.Thm_AesGcmKdw_TStartSeg_out_v5
import Theorems.hex_6f.hex_57.Thm_AesGcmKdw_TStartSeg_out_v6
import Theorems.hex_06.hex_e4.Thm_AesGcmKdw_TStartSeg_out_v7
import Theorems.hex_d6.hex_46.Thm_AesGcmKdw_TStartSeg_out_v9
import Theorems.hex_ed.hex_18.Thm_AesGcmKdw_TStartSeg_out_x0
import Theorems.hex_2e.hex_7e.Thm_AesGcmKdw_TStartSeg_out_x5
import Theorems.hex_d9.hex_4e.Thm_AesGcmKdw_br_c14
import Theorems.hex_8a.hex_be.Thm_AesGcmKdw_goTStart
import Theorems.hex_8a.hex_52.Thm_AesGcmKdw_out_of_ks
import Theorems.hex_cc.hex_61.Thm_AesGcmKdw_sub_off

section
-- module Solutions.AesGcmDebianKdec.Fw.Mem
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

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
      show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat,
      show 8 + (j - 8) = j by omega]

/-- A `read128` inside readable bytes, byte by byte. -/
theorem read128_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 16 ≤ bs.length) (j : Nat) (hj : j < 16) :
    (m.read128 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read128_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Fw.Vec
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem ext8_eq (vm vn : BitVec 128) : ((vm ++ vn) >>> (8 * 8)).truncate 128 = lo vm ++ hi vn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, lo, hi, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

end AesGcmFw
end

section
-- module Solutions.AesGcmDebianKdec.Run2
/-! # Running segments up to a continuation, and the branches -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-! ## The signed conditions after `cmp a, b` -/

/-- Signed and natural order agree below `2^63`. -/
theorem toInt_small (a : BitVec 64) (h : a.toNat < 2 ^ 63) : a.toInt = a.toNat := by
  rw [BitVec.toInt_eq_toNat_cond, if_pos (by omega)]

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.Ops
/-! # Named vector operations, definitionally what the semantics computes

The register results of a straight-line segment are written with these, so that the chunk lemmas
hold by `rfl`.  The `*_eq` lemmas turn them into `lo`/`hi`/`pm` form. -/

set_option autoImplicit false

namespace AesGcmKdw

open Arm64 AesGcmFw

theorem ext8_lohi (n m : BitVec 128) : ext8 n m = lo m ++ hi n := ext8_eq m n

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

/-! ## Stores -/

theorem read8_cells {m m' : Memory} {a : BitVec 64} (h : m'.cells a = m.cells a) :
    m'.read8 a = m.read8 a := by simp only [Memory.read8, h]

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
  rw [read128_congr (m := m) (fun j hj => by rw [add_add_ofNat]; exact hc j hj)]
  apply List.ext_getElem
  · simp [leBytes]; omega
  · intro j h1 h2
    have hj : j < 16 := by simpa [leBytes] using h1
    rw [leBytes_getElem, read128_of h off hn j hj]
    simp

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

/-! ## The loop branch -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.Loop
/-! # The main loop of the 128-bit decrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- The input blocks from `k` on are still those of the message. -/
theorem in_block (L : Layout g m0) {m : Memory} {k : Nat} (M : MemAt g m0 m k) (j : Nat)
    (hk : k ≤ j) (hj : j < g.N) :
    leBytes 16 (m.read128 (g.inp + BitVec.ofNat 64 (16 * j))) = (g.x.drop (16 * j)).take 16 := by
  have hb := L.bound
  refine leBytes_read128 L.inR (16 * j) (by rw [L.xLen]; omega) fun t ht => ?_
  refine M.frame _ fun i hi' e => ?_
  have := L.sep (16 * j + t) i (by omega) (by omega) e
  omega

theorem disj_cells {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {i : Nat} (h : g.Disj a i) : m.cells (a + BitVec.ofNat 64 i) = m0.cells (a + BitVec.ofNat 64 i) :=
  M.frame _ fun j hj => h j (by omega)

theorem disj_read128 {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {o : Nat} (h : ∀ t, t < 16 → g.Disj a (o + t)) :
    m.read128 (a + BitVec.ofNat 64 o) = m0.read128 (a + BitVec.ofNat 64 o) :=
  read128_congr fun t ht => by
    rw [add_add_ofNat]; exact disj_cells M hk (h t ht)

end

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.TRunLem
/-! # The tail of the dec-128 kernel: lane algebra and memory lemmas -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

/-! ## Lanes -/

theorem ext8_self (t : BitVec 128) : ext8 t t = swap64 t := by
  rw [ext8_lohi]; rfl

/-! ## Memory -/

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.TRunInv
/-! # The tail of the dec-128 kernel: invariants at the cascade and at the stages

`CIn k c s`: at the cascade segment `Casc c` (`c = 1 … 7`), `r = N - k ≤ 8 - c` blocks left,
the first block's input and output in `v9`/`v12`, `c - 1` keystream shifts done.
`SIn k i b s`: at stage `i` (`i = 1 … 7`; `8` is `Fin` at `+0xe7c`), block `b = N - 9 + i` loaded
in `v9` with its output in `v12` (not stored), the blocks `k … b-1` hashed into `v17`/`v19`/`v18`
with the powers `H^(N-k) … H^(N-b+1)`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

/-- A table entry read in a memory of the run. -/
theorem tab_read (L : Layout g m0) {m : Memory} {b : Nat} (M : MemAt g m0 m b) (hb : b ≤ g.N)
    (o : Nat) (h1 : 32 ≤ o) (h2 : o + 16 ≤ 224) :
    m.read128 (g.xiP + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) :=
  disj_read128 M hb fun t ht => L.tabD _ (by omega) (by omega)

end

end AesGcmKdw
end

section
-- module Solutions.AesGcmDebianKdec.TRunTS
/-! # The tail of the dec-128 kernel: `TStart` (`+0xbe0 … +0xc14`) and its branch -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

theorem toInt_rem (r : Nat) (h : r ≤ 8) : (BitVec.ofNat 64 (16 * r)).toInt = 16 * r := by
  rw [toInt_small _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]
  push_cast; ring

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem ks_of_tail {k : Nat} {s : State} (I : TailIn pl ex g m0 k s) (j : Nat) (hj : j < 8)
    (hjN : k + j < g.N) : KS g m0 (s.vregs.regs (BitVec.ofNat 5 j)) (k + j) :=
  fun p => I.keystream j hj p hjN

/-- **`TStart`**: to stage 1 (eight blocks left) or to the cascade. -/
theorem tstart_step_oai (hP : opensslDebianAesGcmLib.Placeable pl) (L : Layout g m0) {ivP : BitVec 64}
    {R : BitVec 5 → BitVec 64} (E : REnv g ivP R) {k : Nat} {s : State}
    (I : TailIn pl ex g m0 k s) (hk1 : k < g.N) (hk2 : g.N ≤ k + 8) :
    Reach (P pl ex) s (fun t => SIn pl ex g m0 k 1 k t ∨ CIn pl ex g m0 k 1 t) := by
  have hbd := L.bound
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide)).trans E.r3
  have e4 : s.regs.regs 4#5 = g.inp + BitVec.ofNat 64 (16 * g.N) :=
    (I.xother _ (by decide) (by decide)).trans E.r4
  have trs : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
      s.mem.read128 (s.regs.regs 3#5 + BitVec.ofNat 64 o) = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
    intro o h1 h2
    rw [e3]; exact tab_read L I.mem (by omega) o h1 h2
  have nest : ∀ o : Nat, (s.regs.regs 3#5 + BitVec.ofNat 64 o) + 16#64 =
      s.regs.regs 3#5 + BitVec.ofNat 64 (o + 16) := by
    intro o; rw [BitVec.add_assoc, BitVec.ofNat_add]
  refine goTStart hP s _ I.run I.code I.pc I.al ?_ ?_ ?_
  · intro a len hl
    show s.mem.canRead (s.regs.regs 0#5 + _) len = true
    rw [I.x0, add_add_ofNat]
    exact (I.mem.mono _ _).1 (canRead_slice L.inR _ _ (by rw [L.xLen]; omega))
  · intro a len h1 h2
    show s.mem.canRead (s.regs.regs 3#5 + _) len = true
    rw [e3]; exact (I.mem.mono _ _).1 (L.tabR a len h1 h2)
  intro hrun hpc hCL hsp hal _
  have hx : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 5#5 → (runI iTStart s).regs.regs r = s.regs.regs r := by
    have h : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 5#5 → decide (TStartSeg.sym.x r = .reg r) = true := by
      decide +kernel
    intro r h0 h5
    rw [(TStartSeg.agree s).x, of_decide_eq_true (h r h0 h5)]
    simp only [T.A.den]
  have h5 : s.regs.regs 4#5 - s.regs.regs 0#5 = BitVec.ofNat 64 (16 * (g.N - k)) := by
    rw [e4, I.x0, sub_off _ _ _ (by omega)]; congr 1
    try omega
  refine br_c14 hP (runI iTStart s) _ hrun hCL hpc _ _ (TStartSeg.out_flags s) ?_
  -- facts on the state after the segment
  have v9 : leBytes 16 ((runI iTStart s).vregs.regs 9#5) = inB g k := by
    rw [TStartSeg.out_v9, I.x0]; exact in_block L I.mem k (Nat.le_refl _) hk1
  have v29 : (runI iTStart s).vregs.regs 29#5 = K10 g m0 := by
    rw [TStartSeg.out_v29, BitVec.or_self]; exact I.v27
  have v12 : leBytes 16 ((runI iTStart s).vregs.regs 12#5) = outB g k := by
    rw [TStartSeg.out_v12, BitVec.or_self, I.v27]
    have := ks_of_tail I 0 (by decide) (by omega)
    rw [Nat.add_zero] at this
    exact out_of_ks L this hk1 (by rw [← TStartSeg.out_v9]; exact v9)
  have v16 : (runI iTStart s).vregs.regs 16#5 = swap64 (g.acc k) := by
    rw [TStartSeg.out_v16, ext8_self, I.v19]
  have hv : ∀ j, 1 ≤ j → j < 8 → (runI iTStart s).vregs.regs (BitVec.ofNat 5 j) =
      s.vregs.regs (BitVec.ofNat 5 j) := by
    intro j hj1 hj2
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    · exact TStartSeg.out_v1 s
    · exact TStartSeg.out_v2 s
    · exact TStartSeg.out_v3 s
    · exact TStartSeg.out_v4 s
    · exact TStartSeg.out_v5 s
    · exact TStartSeg.out_v6 s
    · exact TStartSeg.out_v7 s
  have t8 : (runI iTStart s).vregs.regs 25#5 = ext8 (pw g.H 8) (pw g.H 8) := by
    rw [TStartSeg.out_v25, show (0x00000000000000c0#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl,
      nest, trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p8 L.tab.p8
  have t78 : (runI iTStart s).vregs.regs 24#5 = kara (pw g.H 8) ++ kara (pw g.H 7) := by
    rw [TStartSeg.out_v24, show (0x00000000000000c0#64 : BitVec 64) = BitVec.ofNat 64 192 from rfl,
      trs _ (by decide) (by decide)]; exact L.tab.k78
  have t7 : (runI iTStart s).vregs.regs 23#5 = ext8 (pw g.H 7) (pw g.H 7) := by
    rw [TStartSeg.out_v23, show (0x00000000000000a0#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl,
      nest, trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p7 L.tab.p7
  have t6 : (runI iTStart s).vregs.regs 22#5 = ext8 (pw g.H 6) (pw g.H 6) := by
    rw [TStartSeg.out_v22, show (0x00000000000000a0#64 : BitVec 64) = BitVec.ofNat 64 160 from rfl,
      trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p6 L.tab.p6
  have t56 : (runI iTStart s).vregs.regs 21#5 = kara (pw g.H 6) ++ kara (pw g.H 5) := by
    rw [TStartSeg.out_v21, show (0x0000000000000080#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
      nest, trs _ (by decide) (by decide)]; exact L.tab.k56
  have t5 : (runI iTStart s).vregs.regs 20#5 = ext8 (pw g.H 5) (pw g.H 5) := by
    rw [TStartSeg.out_v20, show (0x0000000000000080#64 : BitVec 64) = BitVec.ofNat 64 128 from rfl,
      trs _ (by decide) (by decide)]; exact congrArg₂ ext8 L.tab.p5 L.tab.p5
  have x0 : (runI iTStart s).regs.regs 0#5 = g.inp + BitVec.ofNat 64 (16 * (k + 1)) := by
    rw [TStartSeg.out_x0, I.x0, show (0x0000000000000010#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      add_add_ofNat, show 16 * (k + 1) = 16 * k + 16 by omega]
  have x2 : (runI iTStart s).regs.regs 2#5 = g.out + BitVec.ofNat 64 (16 * k) := by
    rw [hx _ (by decide) (by decide)]; exact I.x2
  have xo : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 2#5 → r ≠ 5#5 →
      (runI iTStart s).regs.regs r = g.r0 r := fun r h0 h2 h5 => by
    rw [hx r h0 h5]; exact I.xother r h0 h2
  have mem : MemAt g m0 (runI iTStart s).mem k := by rw [TStartSeg.out_mem]; exact I.mem
  have hcond : (((0x070#12).zeroExtend 64 : BitVec 64).toInt <
      (s.regs.regs 4#5 - s.regs.regs 0#5).toInt) ↔ g.N = k + 8 := by
    rw [h5, toInt_rem _ (by omega), show ((0x070#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 (16 * 7)
      by decide +kernel, toInt_rem _ (by omega)]
    omega
  have v30 := TStartSeg.out_v30 s
  have v31 := TStartSeg.out_v31 s
  have x5 := TStartSeg.out_x5 s
  generalize runI iTStart s = s' at hrun hCL hsp hal v9 v29 v12 v16 hv t8 t78 t7 t6 t56 t5 x0 x2 xo mem v30 v31 x5 ⊢
  by_cases h8 : g.N = k + 8
  · rw [if_pos (hcond.mpr h8)]
    refine Reach.done (Or.inl ?_)
    exact
      { pc := rfl, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp
        hb := by omega, hkb := Nat.le_refl _, hk8 := hk2, x0 := x0, x2 := x2, xother := xo
        v9 := v9, v12 := v12, v16 := by rw [if_pos rfl]; exact v16, v29 := v29
        ks := fun j hj1 hj2 => by
          show KS g m0 (s'.vregs.regs (BitVec.ofNat 5 j)) _
          rw [hv j hj1 hj2, show k + 1 + (j - 1) = k + j by omega]
          exact ks_of_tail I j hj2 (by omega)
        a17 := fun h => absurd h (by decide), a19 := fun h => absurd h (by decide)
        a18 := fun h => absurd h (by decide)
        tab := ⟨fun _ => t8, fun _ => t78, fun _ => t7, fun _ => t6, fun _ => t56, fun _ => t5,
          fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        v30 := by
          show s'.vregs.regs 30#5 = _
          rw [v30, I.v30, h8]
        v31 := by
          show s'.vregs.regs 31#5 = _
          rw [v31, I.v31]
        mem := mem }
  · rw [if_neg (fun h => h8 (hcond.mp h))]
    refine Reach.done (Or.inr ?_)
    exact
      { pc := rfl, run := hrun, code := hCL, al := hal, sp := hsp.trans I.sp
        hr := by omega, hk := hk1, x0 := x0, x2 := x2
        x5 := by
          show s'.regs.regs 5#5 = _
          rw [x5, h5]
        xother := xo, v9 := v9, v12 := v12, v16 := v16, v29 := v29
        ks1 := fun h => by
          show KS g m0 (s'.vregs.regs (BitVec.ofNat 5 1)) _
          rw [hv 1 (Nat.le_refl _) (by decide)]
          exact ks_of_tail I 1 (by decide) h
        ks := fun j hj1 hj2 hjN => by
          show KS g m0 (s'.vregs.regs (BitVec.ofNat 5 j)) _
          rw [hv j hj1 hj2, show k + j + 1 - 1 = k + j by omega]
          exact ks_of_tail I j hj2 (by omega)
        z := fun h => absurd h (by decide)
        t8 := t8, t7 := t7, t6 := t6, t5 := t5, t56 := t56
        t24 := by rw [if_pos (by decide)]; exact t78
        v30 := by
          show s'.vregs.regs 30#5 = _
          rw [v30, I.v30, show k + 9 - 1 = k + 8 by omega]
        v31 := by
          show s'.vregs.regs 31#5 = _
          rw [v31, I.v31]
        mem := mem }

end

end AesGcmKdw
end

theorem solution : type_of% @AesGcmKdw.tstart_step_oai := @AesGcmKdw.tstart_step_oai
