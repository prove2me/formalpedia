-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.powTwoEqV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:50:09.326444+00:00
-- url     : https://prove2.me/submissions/24b0e18d-8e4d-4b7a-92a9-1b15ac52f260

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : a ^ 2 = a * a := by
  rw [pow_two]
