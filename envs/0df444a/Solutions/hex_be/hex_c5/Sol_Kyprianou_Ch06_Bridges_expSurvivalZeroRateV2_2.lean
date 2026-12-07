-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.expSurvivalZeroRateV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:38.052027+00:00
-- url     : https://prove2.me/submissions/6aa7fa47-827e-4008-87f8-42afbe2e419e

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (t : Real) :
    ENNReal.ofReal (Real.exp (-(0 : Real) * t)) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
