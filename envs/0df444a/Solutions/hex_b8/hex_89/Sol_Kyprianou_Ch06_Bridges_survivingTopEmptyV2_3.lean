-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.survivingTopEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:09.146534+00:00
-- url     : https://prove2.me/submissions/e042976b-211c-419b-a177-5a449e06771a

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution {Omega : Type} (life : Omega → WithTop NNReal) : {w : Omega | (⊤ : WithTop NNReal) < life w} = ∅ := by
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
