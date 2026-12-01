-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.cauchySquareSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:32:56.588677+00:00
-- url     : https://prove2.me/submissions/d00fe885-77f3-4ddc-81d3-22dc6cb5d91b

import Mathlib
set_option autoImplicit false
theorem solution
    (a b : Real) : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg a, sq_nonneg b]
