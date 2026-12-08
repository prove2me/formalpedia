-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.coeLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:02.096539+00:00
-- url     : https://prove2.me/submissions/41e06132-269f-420f-a2c6-051eeaca4ae5

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.Filter.Defs
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false
theorem solution
    (s : NNReal) : (s : WithTop NNReal) < ⊤ := by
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
