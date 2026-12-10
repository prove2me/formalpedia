-- Prove2me | solution 1 for QuantumMolecularMotors.T14_universal_dephasing_silencing_A_ge_2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:15:25.025843+00:00
-- url     : https://prove2.me/submissions/9fdfb0d8-bef9-4785-b8f7-1bca14c56546

import Mathlib

theorem solution (A d : Int) (hA : 2 ≤ A) :
    0 < (A * A) * (A + 2) + (A - 2) * (d * d) := by
  nlinarith [mul_nonneg (by omega : (0:Int) ≤ A-2) (mul_self_nonneg d), mul_nonneg (mul_self_nonneg A) (by omega : (0:Int) ≤ A+2), mul_self_nonneg A]
