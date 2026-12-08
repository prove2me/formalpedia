-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftSubLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:48.014426+00:00
-- url     : https://prove2.me/submissions/41b29d18-62e3-43f1-87a3-5bb43cdf766f

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a s : NNReal) : a - s ≤ a := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
