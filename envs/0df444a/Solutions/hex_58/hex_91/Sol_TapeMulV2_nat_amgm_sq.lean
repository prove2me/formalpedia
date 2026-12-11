-- Prove2me | solution 1 for TapeMulV2.nat_amgm_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:00:57.507411+00:00
-- url     : https://prove2.me/submissions/253bd211-05e9-418b-81d4-4fa3093e649d

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_9e.hex_b9.Thm_TapeMulV2_int_sq_nonneg

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have h : (0 : Int) ≤ ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) :=
    int_sq_nonneg ((a : Int) - (b : Int))
  have hexp1 : ((a : Int) + (b : Int)) * ((a : Int) + (b : Int)) =
      (a : Int) * (a : Int) + 2 * ((a : Int) * (b : Int)) + (b : Int) * (b : Int) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (b : Int) (a : Int)]
    omega
  have hexp2 : ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) =
      (a : Int) * (a : Int) - 2 * ((a : Int) * (b : Int)) + (b : Int) * (b : Int) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b : Int) (a : Int)]
    omega
  have hint : (4 : Int) * ((a : Int) * (b : Int)) ≤ ((a : Int) + (b : Int)) * ((a : Int) + (b : Int)) := by
    omega
  have hcast : ((4 * (a * b) : Nat) : Int) ≤ (((a + b) * (a + b) : Nat) : Int) := by
    simpa [Int.natCast_mul, Int.natCast_add] using hint
  exact Int.ofNat_le.mp hcast
