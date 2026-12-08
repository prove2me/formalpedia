-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.ExpNegMulPosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.662758+00:00
-- url     : https://prove2.me/submissions/1d27e87d-3f51-4256-b525-0d316c086fe9

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution
    (q t : Real) : 0 < Real.exp (-(q * t)) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
