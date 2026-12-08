-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.ofRealExpPos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:04:25.302008+00:00
-- url     : https://prove2.me/submissions/dab2ff60-4369-4e97-8ed9-b1f160f11ce5

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution
    (x : Real) : 0 < ENNReal.ofReal (Real.exp x) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
