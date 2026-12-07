-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.expSurvivalNNZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:17.143507+00:00
-- url     : https://prove2.me/submissions/4bb035c8-d8ca-4694-aa65-a828026cb1b0

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (q : Real) : ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
