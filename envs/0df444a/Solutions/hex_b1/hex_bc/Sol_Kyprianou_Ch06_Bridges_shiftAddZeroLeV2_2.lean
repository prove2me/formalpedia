-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftAddZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:45.869157+00:00
-- url     : https://prove2.me/submissions/c342d86d-f951-44ab-aefc-d6d19ce8228b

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
