-- Prove2me | solution 2 for FiniteFreeRootGaps.dyson_rate_lower_bound_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:16:16.666176+00:00
-- url     : https://prove2.me/submissions/9aaa6dec-289a-48db-b8df-d4331a2af420

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7
import Theorems.hex_68.hex_46.Thm_FiniteFreeRootGaps_int_sq_nonneg

open FiniteFreeRootGaps

theorem solution (L R : Nat) :
    4 * ((L + 1) * (R + 1)) ≤ (L + R + 2) * (L + R + 2) := by
  have h1 : ((L : Int) + R + 2) * ((L : Int) + R + 2) - 4 * (((L : Int) + 1) * ((R : Int) + 1)) =
            ((L : Int) - R) * ((L : Int) - R) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    rw [Int.mul_comm (R : Int) (L : Int)]
    omega
  have hnn := int_sq_nonneg ((L : Int) - R)
  have hint : 4 * (((L : Int) + 1) * ((R : Int) + 1)) ≤ ((L : Int) + R + 2) * ((L : Int) + R + 2) := by
    omega
  have hcast : ((4 * ((L + 1) * (R + 1)) : Nat) : Int) ≤ (((L + R + 2) * (L + R + 2) : Nat) : Int) := by
    simpa [Int.natCast_mul, Int.natCast_add] using hint
  exact Int.ofNat_le.mp hcast
