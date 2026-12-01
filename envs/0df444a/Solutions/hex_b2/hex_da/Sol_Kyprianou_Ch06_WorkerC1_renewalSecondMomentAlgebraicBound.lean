-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.renewalSecondMomentAlgebraicBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:28:56.951151+00:00
-- url     : https://prove2.me/submissions/6bf89810-8512-46d1-9d1c-16b96b592994

import Mathlib
set_option autoImplicit false
theorem solution
    (q r : Real) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hrq : r ≤ q) :
    (1 - q) * (1 + q) / (1 - r) ≤ 2 := by
  have hr1 : r < 1 := lt_of_le_of_lt hrq hq1
  have hpos : (0 : Real) < 1 - r := by linarith
  rw [div_le_iff₀ hpos]
  nlinarith [sq_nonneg (1 - q)]
