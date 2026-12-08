-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftLtIrreflV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:06.924167+00:00
-- url     : https://prove2.me/submissions/78597417-9f82-4c06-bf68-04b9710c23ff

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : ¬ s < s := by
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
