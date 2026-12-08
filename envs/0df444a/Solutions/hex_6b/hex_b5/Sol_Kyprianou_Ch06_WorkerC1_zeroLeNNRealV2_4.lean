-- Prove2me | solution 4 for Kyprianou.Ch06.WorkerC1.zeroLeNNRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.213701+00:00
-- url     : https://prove2.me/submissions/9993e871-9978-47fd-8ece-3ba3ec305da8

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
theorem solution
    (a : NNReal) : 0 ≤ a := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
