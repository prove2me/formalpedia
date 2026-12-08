-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.coeLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:49.351077+00:00
-- url     : https://prove2.me/submissions/ccb769ce-618f-4aed-a3d3-8bb9fecf9995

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
