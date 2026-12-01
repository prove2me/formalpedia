-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalPosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:11:05.860436+00:00
-- url     : https://prove2.me/submissions/9e1c9558-3bc6-4a01-b04f-3c87e349c521

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (q t : Real) :
    0 < ENNReal.ofReal (Real.exp (-q * t)) := by
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
