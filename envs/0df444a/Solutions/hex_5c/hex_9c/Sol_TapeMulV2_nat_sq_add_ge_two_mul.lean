-- Prove2me | solution 1 for TapeMulV2.nat_sq_add_ge_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:01:14.155016+00:00
-- url     : https://prove2.me/submissions/36ad0baa-0d16-4305-98c5-afa7a665d690

import Definitions.hex_3f.hex_f6.Def_TapeMultiplicationV2_927T02
import Theorems.hex_9e.hex_b9.Thm_TapeMulV2_int_sq_nonneg

open TapeMulV2 TapeMulV2.DyadicVec TapeMulV2.DyadicMat DyadicVec DyadicMat

theorem solution (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  have h := int_sq_nonneg ((a : Int) - (b : Int))
  have hexp : ((a : Int) - (b : Int)) * ((a : Int) - (b : Int)) =
      (a : Int) * (a : Int) - 2 * ((a : Int) * (b : Int)) + (b : Int) * (b : Int) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b : Int) (a : Int)]
    omega
  have hint : (2 : Int) * ((a : Int) * (b : Int)) ≤ (a : Int) * (a : Int) + (b : Int) * (b : Int) := by
    omega
  have hcast : ((2 * (a * b) : Nat) : Int) ≤ ((a * a + b * b : Nat) : Int) := by
    simpa [Int.natCast_mul, Int.natCast_add] using hint
  exact Int.ofNat_le.mp hcast
