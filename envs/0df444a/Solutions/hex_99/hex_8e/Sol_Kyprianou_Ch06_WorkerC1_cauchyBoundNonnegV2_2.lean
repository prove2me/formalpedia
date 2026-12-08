-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.cauchyBoundNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:29.726246+00:00
-- url     : https://prove2.me/submissions/f9916f3c-16f7-48f0-bc9f-7e5ff7639d74

import Mathlib
set_option autoImplicit false
theorem solution
    (c1 c2 : Real) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) : 0 ≤ 2 * (c1 + c2) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
