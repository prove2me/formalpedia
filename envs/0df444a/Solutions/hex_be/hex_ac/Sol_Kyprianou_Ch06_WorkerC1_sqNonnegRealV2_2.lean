-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.sqNonnegRealV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:01.875483+00:00
-- url     : https://prove2.me/submissions/77698321-f121-42fd-962e-cae9ab53b74d

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : 0 ≤ a ^ 2 := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
