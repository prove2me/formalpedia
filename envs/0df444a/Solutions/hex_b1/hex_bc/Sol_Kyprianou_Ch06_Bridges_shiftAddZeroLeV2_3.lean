-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftAddZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.193309+00:00
-- url     : https://prove2.me/submissions/30b7485e-2ccf-4f65-b047-13967a9310d4

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : a + 0 ≤ a := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
