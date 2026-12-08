-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.ExpNegMulPosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:04:28.357627+00:00
-- url     : https://prove2.me/submissions/351458ea-9be4-4b7f-a6c8-9f5083430cf7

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
