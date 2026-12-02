-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.addMulV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T07:02:43.011778+00:00
-- url     : https://prove2.me/submissions/2a45bfba-fcd2-4be8-953b-d238b5d62226

import Mathlib
set_option autoImplicit false
theorem solution
    (a b c : Real) : (a + b) * c = a * c + b * c := by
  rw [add_mul]
