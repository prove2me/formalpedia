-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC.expPosRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:30.193487+00:00
-- url     : https://prove2.me/submissions/a85aeaa3-da2a-406f-82ca-80016b36fdb0

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
theorem solution (x : Real) : 0 < Real.exp x := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
