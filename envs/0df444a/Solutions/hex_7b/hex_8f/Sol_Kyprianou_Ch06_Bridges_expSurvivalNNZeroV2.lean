-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalNNZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:30:28.917367+00:00
-- url     : https://prove2.me/submissions/deba666c-c755-4421-9c09-98187dca07cf

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (q : Real) : ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) = 1 := by
  simp
