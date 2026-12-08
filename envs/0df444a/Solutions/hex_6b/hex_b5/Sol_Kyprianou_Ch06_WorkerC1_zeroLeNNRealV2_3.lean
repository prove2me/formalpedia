-- Prove2me | solution 3 for Kyprianou.Ch06.WorkerC1.zeroLeNNRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:45.812056+00:00
-- url     : https://prove2.me/submissions/9322cd7e-d1d7-4218-b5d6-f9371f68a2a2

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
