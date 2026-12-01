-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalAtZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:08:58.277155+00:00
-- url     : https://prove2.me/submissions/af435cc3-dc9a-4725-9d2f-f3a38232e10f

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (q : Real) :
    ENNReal.ofReal (Real.exp (-q * (0 : Real))) = 1 := by
  simp
