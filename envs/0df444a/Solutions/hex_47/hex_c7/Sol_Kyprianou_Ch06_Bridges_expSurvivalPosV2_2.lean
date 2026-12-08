-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.expSurvivalPosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:04:26.281096+00:00
-- url     : https://prove2.me/submissions/40e5b67f-420c-47ba-8d83-d0c26a76486b

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (q t : Real) :
    0 < ENNReal.ofReal (Real.exp (-q * t)) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
