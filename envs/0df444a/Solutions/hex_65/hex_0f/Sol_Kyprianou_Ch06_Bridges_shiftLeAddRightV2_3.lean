-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftLeAddRightV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:33.130928+00:00
-- url     : https://prove2.me/submissions/0e0b1f25-b8bc-403e-8cd6-3ff0d565aa89

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s t : NNReal) : t ≤ s + t := by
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
