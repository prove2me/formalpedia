-- Prove2me | solution 1 for AesGcmAllKenc256.seg_ghash_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:57:34.680357+00:00
-- url     : https://prove2.me/submissions/e36e5e04-fe02-43fa-8791-0fddc575c820

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_50.hex_0f.Def_Kd256B002
import Theorems.hex_2a.hex_34.Thm_AesGcmAllKenc256_ghash_step_e256
import Theorems.hex_c2.hex_d2.Thm_AesGcmAllKenc256_y_length_e256

section
-- module Solutions.AesGcmKencD256.AllFw_Mem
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

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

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

/-! ## Writing -/

end AesGcmAllFw
end

section
-- module Solutions.AesGcmKencD256.AllGhash_Math
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmAllFw

/-! ## `polyMul` -/

/-! ## `montReduce` is linear -/

/-! ## The Karatsuba form of a 256-bit product -/

/-! ## The field -/

/-! ## Products against the twisted table -/

/-! ## GHASH -/

theorem G_append (H Y : BitVec 128) (a b : List (BitVec 128)) : G H Y (a ++ b) = G H (G H Y a) b := by
  simp [G, List.foldl_append]

end AesGcmGh
end

section
-- module Solutions.AesGcmKencD256.AllKenc_KdecCtr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmAllKencMath

open AesGcmDebian Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

theorem chunks16_length (x : List (BitVec 8)) (n : Nat) (hx : x.length = 16 * n) :
    (chunks16 x).length = n := by
  simp [chunks16, hx]; omega

theorem chunks16_getElem (x : List (BitVec 8)) (i : Nat) (hi : i < (chunks16 x).length) :
    (chunks16 x)[i] = (x.drop (16 * i)).take 16 := by
  simp [chunks16]

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmAllKencMath
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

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

theorem read64_congr {m m' : Memory} {a : BitVec 64}
    (h : ∀ j, j < 8 → m'.cells (a + BitVec.ofNat 64 j) = m.cells (a + BitVec.ofNat 64 j)) :
    m'.read64 a = m.read64 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have e : ∀ n : Memory, (n.read64 a).getLsbD i =
      (n.read8 (a + BitVec.ofNat 64 (i / 8))).getLsbD (i % 8) := by
    intro n
    rw [← read64_byte n a (i / 8) (by omega)]
    simp [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, Nat.div_add_mod,
      -BitVec.getLsbD_eq_getElem]
  rw [e, e, read8_cells (h (i / 8) (by omega))]

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

theorem chunks16_map (l : List (BitVec 8)) (n : Nat) (hl : l.length = 16 * n) :
    chunks16 l = (List.range n).map fun j => (l.drop (16 * j)).take 16 := by
  apply List.ext_getElem
  · rw [AesGcmAllKencMath.chunks16_length l n hl]; simp
  · intro i h1 h2
    rw [AesGcmAllKencMath.chunks16_getElem]; simp

/-! ## The loop branch -/

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_LoopInv
/-! # The invariant of the main loop of the 256-bit encrypt kernel

`Layout g m0`: what is known of the memory `m0` the invariant refers to (any memory from which only
output bytes below the current block differ). `At pl g off k s`: at function offset `off`, with `k`
blocks encrypted and written, the last eight of them still in `v8`–`v15` and not yet hashed.

`hsigned` (the input does not cross the signed boundary `2^63`) is NOT implied by the published
contract `kernelSpec`; the code compares pointers with signed `b.ge`/`b.lt`. -/

set_option autoImplicit false

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

theorem acc_step {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j + 8 ≤ g.N)
    (f : Nat → BitVec 128)
    (hf : ∀ i, i < 8 → f i = blockOfBytes ((g.y.drop (16 * (j + i))).take 16)) :
    G g.H (g.acc j) ((List.range 8).map f) = g.acc (j + 8) := by
  have hy := y_length_e256 L
  unfold LG.acc
  rw [← G_append]
  congr 1
  have e : g.y.take (16 * (j + 8)) = g.y.take (16 * j) ++ (g.y.drop (16 * j)).take 128 := by
    rw [show 16 * (j + 8) = 16 * j + 128 by omega, List.take_add]
  have l1 : (g.y.take (16 * j)).length = 16 * j := by rw [List.length_take]; omega
  have l2 : ((g.y.drop (16 * j)).take 128).length = 16 * 8 := by
    rw [List.length_take, List.length_drop]; omega
  rw [e, AesGcmAllKencMath.chunks16_append _ _ j l1, List.map_append, chunks16_map _ 8 l2, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi'
  have hi8 : i < 8 := List.mem_range.mp hi'
  rw [Function.comp_apply, hf i hi8, List.drop_take, List.take_take, List.drop_drop,
    Nat.min_eq_left (by omega), Nat.mul_add]

end AesGcmAllKenc256
end

section
-- module Solutions.AesGcmKencD256.AllKenc256_Loop
/-! # The main loop of the 256-bit encrypt kernel and the segment after it

`body_step` (one iteration, `+0x390 … +0x7f4`), `loop_run` (from `+0x390` to `+0x7f8`),
`after_loop` (`+0x7f8 … +0xbe0`), `loop_to_tail`. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmAllKenc256

open Arm64 Arm64.Obj AesGcmAllFw AesGcmDebian AesGcmDebianAll AesGcmGh Sp80038D Fips197

attribute [local irreducible] aese mc pmull pmull2 rev32s add4s ext8 trn AesGcmAllFw.rev64
  Arm64.Memory.read128 Arm64.polyMul

section
variable {pl : Placement} {ex : String → Option (State → State)} {g : LG} {m0 : Memory}

theorem disj_cells {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {i : Nat} (h : g.Disj a i) : m.cells (a + BitVec.ofNat 64 i) = m0.cells (a + BitVec.ofNat 64 i) :=
  M.frame _ fun j hj => h j (by omega)

theorem disj_read128 {m : Memory} {k : Nat} (M : MemAt g m0 m k) (hk : k ≤ g.N) {a : BitVec 64}
    {o : Nat} (h : ∀ t, t < 16 → g.Disj a (o + t)) :
    m.read128 (a + BitVec.ofNat 64 o) = m0.read128 (a + BitVec.ofNat 64 o) :=
  read128_congr fun t ht => by
    rw [add_add_ofNat]; exact disj_cells M hk (h t ht)

/-- Table, round keys and reduction constant, read in the current state. -/
theorem env_reads (L : Layout g m0) {s : State} {off k : Nat} (I : At pl ex g m0 off k s)
    (hk : k ≤ g.N) :
    TabOk g.H (tab s) ∧ redc s = AesGcmGh.c64 ∧ KeysOk g.key (rk s) := by
  have e3 : s.regs.regs 3#5 = g.xiP := (I.xother _ (by decide) (by decide)).trans I.x3
  have e8 : s.regs.regs 8#5 = g.keyP := (I.xother _ (by decide) (by decide)).trans I.x8
  have e10 : s.regs.regs 10#5 = g.cP := (I.xother _ (by decide) (by decide)).trans I.x10
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ o, 32 ≤ o → o + 16 ≤ 224 →
        tab s o = m0.read128 (g.xiP + BitVec.ofNat 64 o) := by
      intro o h1 h2
      show s.mem.read128 _ = _
      rw [e3]
      exact disj_read128 I.mem hk fun t ht => L.tabD _ (by omega) (by omega)
    have T := L.tab
    constructor
    · rw [e 32 (by decide) (by decide)]; exact T.p1
    · rw [e 48 (by decide) (by decide)]; exact T.k12
    · rw [e 64 (by decide) (by decide)]; exact T.p2
    · rw [e 80 (by decide) (by decide)]; exact T.p3
    · rw [e 96 (by decide) (by decide)]; exact T.k34
    · rw [e 112 (by decide) (by decide)]; exact T.p4
    · rw [e 128 (by decide) (by decide)]; exact T.p5
    · rw [e 144 (by decide) (by decide)]; exact T.k56
    · rw [e 160 (by decide) (by decide)]; exact T.p6
    · rw [e 176 (by decide) (by decide)]; exact T.p7
    · rw [e 192 (by decide) (by decide)]; exact T.k78
    · rw [e 208 (by decide) (by decide)]; exact T.p8
  · have h : s.mem.read64 g.cP = m0.read64 g.cP :=
      read64_congr fun t ht => disj_cells I.mem hk (L.cD t ht)
    show lo ((s.mem.read64 (s.regs.regs 10#5)).zeroExtend 128) = _
    rw [e10, h, L.cVal]
    decide
  · intro j hj
    have : rk s j = m0.read128 (g.keyP + BitVec.ofNat 64 (16 * j)) := by
      show s.mem.read128 _ = _
      rw [e8]
      exact disj_read128 I.mem hk fun t ht => L.keyD _ (by omega)
    rw [this]; exact L.keys j hj

/-- The GHASH step of either segment. -/
theorem seg_ghash_e256_oai (L : Layout g m0) {s : State} {off k : Nat} (I : At pl ex g m0 off k s)
    (hk : k ≤ g.N) :
    red8 (redc s) (accL (pows s)) (accH (pows s)) (accM (mids s)) = g.acc k := by
  obtain ⟨T, c, _⟩ := env_reads L I hk
  have h8 := I.ge8
  rw [ghash_step_e256 s g.H (g.acc (k - 8)) T c I.v19,
    acc_step L (k - 8) (by omega) (gblk s) (fun i hi' => by
      unfold gblk; rw [I.ct i hi']),
    show k - 8 + 8 = k by omega]

end

end AesGcmAllKenc256
end

theorem solution : type_of% @AesGcmAllKenc256.seg_ghash_e256_oai := @AesGcmAllKenc256.seg_ghash_e256_oai
