-- Prove2me | solution 1 for FiniteFreeRootGaps.degree2_additive_pythagorean
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:14:01.296611+00:00
-- url     : https://prove2.me/submissions/2f20284f-3bd2-4bf0-b482-814e30aed762

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution (e1 e2 f1 f2 : Int) :
    2 * ((e1 + f1) * (e1 + f1)) - 4 * (2 * e2 + 2 * f2 + e1 * f1) =
    2 * (e1 * e1 - 4 * e2) + 2 * (f1 * f1 - 4 * f2) := by
  have hsq : (e1 + f1) * (e1 + f1) = e1 * e1 + 2 * (e1 * f1) + f1 * f1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm f1 e1]; omega
  rw [hsq]
  omega
