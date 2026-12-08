-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.constMeasureMulNonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:03.427759+00:00
-- url     : https://prove2.me/submissions/e914c34d-bf1f-41e4-9108-a835465e4036

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
