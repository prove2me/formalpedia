-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.withTopTopNotLeCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:49.517937+00:00
-- url     : https://prove2.me/submissions/b9c6b431-1011-4cfc-bdc0-9ef1af28a5f7

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : ¬ ⊤ ≤ (s : WithTop NNReal) := by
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
