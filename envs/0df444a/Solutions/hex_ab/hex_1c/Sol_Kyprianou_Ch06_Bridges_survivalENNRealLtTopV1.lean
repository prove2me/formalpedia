-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalENNRealLtTopV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:18:48.195576+00:00
-- url     : https://prove2.me/submissions/36eff0c7-e8f1-4c5b-8860-8bbd087dd27b

import Mathlib
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

theorem solution
    (q s : Real) : ENNReal.ofReal (Real.exp (-q * s)) < ⊤ := by
  exact ENNReal.ofReal_lt_top
