-- Prove2me | solution 1 for QuantumMolecularMotors.T25_load_nogo_sum_of_squares_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:13:45.249017+00:00
-- url     : https://prove2.me/submissions/05b4ac7c-72bf-419a-b512-0c467f96e6bf

import Mathlib

theorem solution (A : Int) (hA : 0 ≤ A) :
    A * A * A - 6 * (A * A) + 4 * A + 24
      = A * ((A - 4) * (A - 4)) + 2 * ((A - 3) * (A - 3)) + 6 ∧
    0 < A * ((A - 4) * (A - 4)) + 2 * ((A - 3) * (A - 3)) + 6 := by
  refine ⟨by ring, ?_⟩
  nlinarith [mul_nonneg hA (mul_self_nonneg (A-4)), mul_self_nonneg (A-3)]
