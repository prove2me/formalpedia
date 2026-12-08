-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC.ofRealExpPos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.672481+00:00
-- url     : https://prove2.me/submissions/9c5bff18-5ded-45eb-8b17-42fe36d91853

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
