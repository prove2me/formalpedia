-- Prove2me | solution 2 for Kyprianou.Ch06.WorkerC1.cauchyNonnegAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:29.407486+00:00
-- url     : https://prove2.me/submissions/7f7beb13-62e8-4b22-a599-b093bdc345bf

import Mathlib
set_option autoImplicit false
theorem solution
    (c1 c2 : Real) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) : 0 ≤ 2 * (c1 + c2) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
