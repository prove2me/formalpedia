-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.realExpNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.175597+00:00
-- url     : https://prove2.me/submissions/e3c32809-0245-4b9b-ab4e-b1588bb78766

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
