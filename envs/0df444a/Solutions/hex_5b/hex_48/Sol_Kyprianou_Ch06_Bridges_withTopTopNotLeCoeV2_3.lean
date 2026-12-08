-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.withTopTopNotLeCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:01.122574+00:00
-- url     : https://prove2.me/submissions/6ee3f9d4-269c-49a6-be96-999c6f59bb1a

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
