-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftLeAddV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:33.192491+00:00
-- url     : https://prove2.me/submissions/731e7cde-3ffb-41a6-850f-5c191164f20d

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s t : NNReal) : s ≤ s + t := by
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
