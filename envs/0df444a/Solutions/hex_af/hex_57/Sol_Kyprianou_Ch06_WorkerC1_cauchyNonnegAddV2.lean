-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.cauchyNonnegAddV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:52:46.170072+00:00
-- url     : https://prove2.me/submissions/dec9e4a8-d397-4339-96f3-8c5e2287237e

import Mathlib
set_option autoImplicit false
theorem solution
    (c1 c2 : Real) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) :
    0 ≤ 2 * (c1 + c2) := by
  linarith
