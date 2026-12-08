-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.realExpNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:46.087126+00:00
-- url     : https://prove2.me/submissions/e62ac580-36c3-443d-8768-608933ca14a9

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution (x : Real) : 0 ≤ Real.exp x := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
