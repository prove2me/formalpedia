-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftLtIrreflV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:47.511484+00:00
-- url     : https://prove2.me/submissions/40d2fd00-dd85-4a04-8faa-11dbdff990ba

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
