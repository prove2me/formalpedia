-- Prove2me | solution 1 for AesGcmKdec.ctr_bytes_e192
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:32:55.649285+00:00
-- url     : https://prove2.me/submissions/7f6fdc39-567c-45c4-8b3c-1a9d58524f66

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_a7.hex_b7.Def_Ke192B000
import Theorems.hex_cc.hex_c5.Thm_AesGcmKdec_incN_eq_e192

section
-- module Solutions.AesGcmKencC192.Kdec_Ctr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

open AesGcmDebian Sp80038D Fips197 AesGcmGh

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
theorem ctr_bytes_e192_oai (i : Nat) (v : BitVec 128) :
    leBytes 16 (rev32q (addTop (BitVec.ofNat 32 i) (rev32q v))) =
      bytesOfBlock (incN i (blockOfBytes (leBytes 16 v))) := by
  rw [rev32q_addTop_rev32q, incN_eq_e192]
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

theorem solution : type_of% @AesGcmKdec.ctr_bytes_e192_oai := @AesGcmKdec.ctr_bytes_e192_oai
