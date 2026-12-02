-- Prove2me | solution 1 for AesGcmKdw256.ctrBlk_bytes_dd
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:36:04.075894+00:00
-- url     : https://prove2.me/submissions/f57299b8-a429-43a5-b585-bbfa9bf65c72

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
import Definitions.hex_ac.hex_4e.Def_KdwD000

section
-- module Solutions.AesGcmDebianAllKdecC.Base.Ctr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Sp80038D Fips197 AesGcmGh

/-! ## Chunks -/

/-! ## Counter mode, block by block -/

/-! ## The code's counter -/

theorem ex_hi (a : BitVec 32) (b c d : BitVec 32) :
    (a ++ b ++ c ++ d).extractLsb' 96 32 = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : ¬ 96 + i < 32 := by omega
  have h2 : ¬ 96 + i - 32 < 32 := by omega
  have h3 : ¬ 96 + i - 32 - 32 < 32 := by omega
  have e : 96 + i - 32 - 32 - 32 = i := by omega
  rw [BitVec.getLsbD_extractLsb']
  simp only [BitVec.getLsbD_append, h1, h2, h3, ↓reduceIte, e, hi, decide_true, Bool.true_and]

theorem rev32q_addTop_rev32q (i : BitVec 32) (v : BitVec 128) :
    rev32q (addTop i (rev32q v)) =
      bswap32 (bswap32 (v.extractLsb' 96 32) + i) ++ v.extractLsb' 0 96 := by
  have h1 : (rev32q v).extractLsb' 96 32 = bswap32 (v.extractLsb' 96 32) := ex_hi _ _ _ _
  have h2 : (rev32q v).extractLsb' 0 96 =
      bswap32 (v.extractLsb' 64 32) ++ bswap32 (v.extractLsb' 32 32) ++ bswap32 (v.extractLsb' 0 32) := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [rev32q, bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    interval_cases j <;> simp
  unfold addTop
  rw [h1, h2]
  generalize bswap32 (v.extractLsb' 96 32) + i = t
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [rev32q, bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem inc32_eq (X : BitVec 128) :
    inc32 X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32) := by
  have e : (X + 1#128).extractLsb' 0 32 = X.extractLsb' 0 32 + 1#32 := by
    rw [← BitVec.setWidth_eq_extractLsb' (by omega), ← BitVec.setWidth_eq_extractLsb' (by omega),
      BitVec.setWidth_add _ _ (by omega)]
    rfl
  rw [← e]
  unfold inc32
  rw [show (X + 1 : BitVec 128) = X + 1#128 from rfl]
  generalize X + 1#128 = Y
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not]
  interval_cases i <;> simp

theorem incN_eq (n : Nat) (X : BitVec 128) :
    incN n X = X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + BitVec.ofNat 32 n) := by
  induction n generalizing X with
  | zero =>
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    show X.getLsbD i = (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 0#32)).getLsbD i
    rw [BitVec.add_zero, BitVec.getLsbD_append]
    by_cases h : i < 32
    · simp [h]
    · simp only [h, BitVec.getLsbD_extractLsb', decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [show 32 + (i - 32) = i by omega, decide_eq_true (by omega : i - 32 < 96), Bool.true_and]
  | succ n ih =>
    show incN n (inc32 X) = _
    rw [ih, inc32_eq]
    have h1 : (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32)).extractLsb' 32 96 =
        X.extractLsb' 32 96 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have : ¬ 32 + i < 32 := by omega
      rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, if_neg (by simpa using this),
        show 32 + i - 32 = i by omega, BitVec.getLsbD_extractLsb']
      simp [hi]
    have h2 : (X.extractLsb' 32 96 ++ (X.extractLsb' 0 32 + 1#32)).extractLsb' 0 32 =
        X.extractLsb' 0 32 + 1#32 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append, if_pos (by simpa using hi)]
      simp [hi]
    rw [h1, h2, BitVec.add_assoc]
    congr 2
    apply BitVec.eq_of_toNat_eq
    simp [Nat.add_comm]

/-- The block (SP 800-38D) held by the 16 bytes of the register value `v` is `v` with its bytes
reversed. -/
theorem blockOfBytes_leBytes (v : BitVec 128) :
    blockOfBytes (leBytes 16 v) =
      v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8 ++
      v.extractLsb' 32 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 56 8 ++
      v.extractLsb' 64 8 ++ v.extractLsb' 72 8 ++ v.extractLsb' 80 8 ++ v.extractLsb' 88 8 ++
      v.extractLsb' 96 8 ++ v.extractLsb' 104 8 ++ v.extractLsb' 112 8 ++ v.extractLsb' 120 8 := by
  have h : leBytes 16 v = [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8,
      v.extractLsb' 24 8, v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8,
      v.extractLsb' 56 8, v.extractLsb' 64 8, v.extractLsb' 72 8, v.extractLsb' 80 8,
      v.extractLsb' 88 8, v.extractLsb' 96 8, v.extractLsb' 104 8, v.extractLsb' 112 8,
      v.extractLsb' 120 8] := rfl
  rw [h]
  generalize v.extractLsb' 0 8 = a0, v.extractLsb' 8 8 = a1, v.extractLsb' 16 8 = a2,
    v.extractLsb' 24 8 = a3, v.extractLsb' 32 8 = a4, v.extractLsb' 40 8 = a5,
    v.extractLsb' 48 8 = a6, v.extractLsb' 56 8 = a7, v.extractLsb' 64 8 = a8,
    v.extractLsb' 72 8 = a9, v.extractLsb' 80 8 = a10, v.extractLsb' 88 8 = a11,
    v.extractLsb' 96 8 = a12, v.extractLsb' 104 8 = a13, v.extractLsb' 112 8 = a14,
    v.extractLsb' 120 8 = a15
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  interval_cases i <;> simp

/-- **The code's counter.** Byte-reversing the lanes of the counter block `v`, adding `i` to the top
lane and byte-reversing again gives the bytes of `inc_32` applied `i` times. -/
theorem ctr_bytes (i : Nat) (v : BitVec 128) :
    leBytes 16 (rev32q (addTop (BitVec.ofNat 32 i) (rev32q v))) =
      bytesOfBlock (incN i (blockOfBytes (leBytes 16 v))) := by
  rw [rev32q_addTop_rev32q, incN_eq]
  have h1 : (blockOfBytes (leBytes 16 v)).extractLsb' 0 32 = bswap32 (v.extractLsb' 96 32) := by
    rw [blockOfBytes_leBytes]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [bswap32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    interval_cases j <;> simp
  have h2 : bytesOfBlock ((blockOfBytes (leBytes 16 v)).extractLsb' 32 96 ++
        (bswap32 (v.extractLsb' 96 32) + BitVec.ofNat 32 i)) =
      leBytes 16 (bswap32 (bswap32 (v.extractLsb' 96 32) + BitVec.ofNat 32 i) ++
        v.extractLsb' 0 96) := by
    rw [blockOfBytes_leBytes]
    generalize bswap32 (v.extractLsb' 96 32) + BitVec.ofNat 32 i = t
    unfold bytesOfBlock leBytes
    apply List.map_congr_left
    intro k hk
    have hk : k < 16 := List.mem_range.mp hk
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [bswap32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    interval_cases k <;> interval_cases j <;> simp
  rw [h1, h2]

/-! ## GHASH over byte strings -/

/-! ## Aggregated GHASH -/

end AesGcmKdec
end

section
-- module Solutions.AesGcmDebianAllKdecC.K256.LoopMath
/-! # The segments' math against FIPS 197 and SP 800-38D

`rev32s`/`add4s`/`ctrN` are the counter `inc_32`; `aes14` is `encrypt`; `red8`/`accL`/`accH`/`accM`
over the table `htable H` are GHASH. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKdw256
open AesGcmKdw

open AesGcmDebian hiding EnvOk publicOk internalOk withData HooksOk
open AesGcmDebianAll
open Arm64 AesGcmAllFw AesGcmGh Sp80038D Fips197

attribute [local irreducible] Arm64.Memory.read128 Arm64.polyMul

/-! ## Byte order -/

/-! ## The counter -/

theorem lane_rev (w : BitVec 32) :
    ((w &&& 255#32) <<< 24 ||| (w >>> 8 &&& 255#32) <<< 16 ||| (w >>> 16 &&& 255#32) <<< 8 |||
      w >>> 24 &&& 255#32) = AesGcmKdec.bswap32 w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [AesGcmKdec.bswap32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp [-BitVec.getLsbD_eq_getElem]

theorem rev32s_eq (v : BitVec 128) : rev32s v = AesGcmKdec.rev32q v := by
  simp [rev32s, List.range']
  simp only [lane_rev]
  rfl

theorem ctrBlk_bytes_dd_oai (c0 : BitVec 128) (j : Nat) :
    leBytes 16 (ctrBlk c0 j) = bytesOfBlock (incN j (blockOfBytes (leBytes 16 c0))) := by
  rw [ctrBlk, rev32s_eq]; exact AesGcmKdec.ctr_bytes j c0

/-! ## The cipher -/

/-! ## The table -/

end AesGcmKdw256
end

theorem solution : type_of% @AesGcmKdw256.ctrBlk_bytes_dd_oai := @AesGcmKdw256.ctrBlk_bytes_dd_oai
