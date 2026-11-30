-- Prove2me | solution 1 for AesGcmKenc256.acc_step_e256
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:39:00.363127+00:00
-- url     : https://prove2.me/submissions/f35ac078-735a-456f-ab62-91c7afce5a6c

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_b6.hex_88.Def_Ke256B000
import Theorems.hex_b3.hex_4d.Thm_AesGcmKenc256_y_length_e256

section
-- module Solutions.AesGcmKencC256.Ghash_Math
/-! # The code's Karatsuba products and reduction, in terms of `clmul`, `montReduce` and `•` -/

namespace AesGcmGh

open AesGcmDebian Polynomial AesGcmFw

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
-- module Solutions.AesGcmKencC256.Kdec_Ctr
/-! # Mathematics of the unroll8 decrypt kernels, independent of the machine code

* counter mode over whole blocks, block by block (`gctr_blocks`);
* the code's 32-bit counter (`rev32`, add to lane 3, `rev32`) is `incN` (`ctr_bytes`);
* GHASH over concatenated byte strings (`ghashFrom_append`);
* the aggregated GHASH of any number of blocks with one sum of products by `H^n … H^1`
  (`G_agg`), which the kernels use with 1 to 8 blocks. -/

namespace AesGcmKdec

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

end AesGcmKdec
end

section
-- module Solutions.AesGcmKencC256.Kenc256_LoopMem
/-! # Memory facts for the loop: 128-bit stores, reads of unchanged cells, the table layout -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

/-! ## Stores -/

/-! ## Reads -/

/-! ## The table and the key from their bytes -/

/-! ## Block lists -/

theorem chunks16_map (l : List (BitVec 8)) (n : Nat) (hl : l.length = 16 * n) :
    chunks16 l = (List.range n).map fun j => (l.drop (16 * j)).take 16 := by
  apply List.ext_getElem
  · rw [AesGcmKdec.chunks16_length l n hl]; simp
  · intro i h1 h2
    rw [AesGcmKdec.chunks16_getElem]; simp

/-! ## The loop branch -/

end AesGcmKenc256
end

section
-- module Solutions.AesGcmKencC256.Kenc256_LoopInv
/-! # The invariant of the main loop of the 256-bit encrypt kernel

`Layout g m0`: what is known of the memory `m0` the invariant refers to (any memory from which only
output bytes below the current block differ). `At pl g off k s`: at function offset `off`, with `k`
blocks encrypted and written, the last eight of them still in `v8`–`v15` and not yet hashed.

`hsigned` (the input does not cross the signed boundary `2^63`) is NOT implied by the published
contract `kernelSpec`; the code compares pointers with signed `b.ge`/`b.lt`. -/

set_option autoImplicit false

namespace AesGcmKenc256

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian AesGcmGh Sp80038D Fips197

theorem acc_step_e256_oai {g : LG} {m0 : Memory} (L : Layout g m0) (j : Nat) (hj : j + 8 ≤ g.N)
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
  rw [e, AesGcmKdec.chunks16_append _ _ j l1, List.map_append, chunks16_map _ 8 l2, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi'
  have hi8 : i < 8 := List.mem_range.mp hi'
  rw [Function.comp_apply, hf i hi8, List.drop_take, List.take_take, List.drop_drop,
    Nat.min_eq_left (by omega), Nat.mul_add]

end AesGcmKenc256
end

theorem solution : type_of% @AesGcmKenc256.acc_step_e256_oai := @AesGcmKenc256.acc_step_e256_oai
