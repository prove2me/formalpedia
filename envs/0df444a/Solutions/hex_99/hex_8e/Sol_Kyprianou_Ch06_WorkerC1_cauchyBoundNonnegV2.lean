-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.cauchyBoundNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:46:00.155015+00:00
-- url     : https://prove2.me/submissions/50e3d137-0e7e-44f8-8740-1e4e750c7b19

import Mathlib
set_option autoImplicit false
theorem solution
    (c1 c2 : Real) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) :
    0 ≤ 2 * (c1 + c2) := by
  linarith
