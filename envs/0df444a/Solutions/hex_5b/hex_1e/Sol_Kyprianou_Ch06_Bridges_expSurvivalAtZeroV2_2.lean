-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.expSurvivalAtZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:37.541485+00:00
-- url     : https://prove2.me/submissions/e8cac141-d7a2-4d19-b7c5-53cbc5a1d41c

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (q : Real) :
    ENNReal.ofReal (Real.exp (-q * (0 : Real))) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
