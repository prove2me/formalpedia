-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalZeroRateV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:09:22.800159+00:00
-- url     : https://prove2.me/submissions/18d6df32-bd96-4967-953c-1d29878d8ebf

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (t : Real) :
    ENNReal.ofReal (Real.exp (-(0 : Real) * t)) = 1 := by
  simp
