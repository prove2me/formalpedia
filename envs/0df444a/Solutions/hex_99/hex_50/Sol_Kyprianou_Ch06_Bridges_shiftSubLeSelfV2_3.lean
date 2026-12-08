-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftSubLeSelfV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:11.802488+00:00
-- url     : https://prove2.me/submissions/6ac55cd3-6399-489b-92d3-aeeb07d115a9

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
