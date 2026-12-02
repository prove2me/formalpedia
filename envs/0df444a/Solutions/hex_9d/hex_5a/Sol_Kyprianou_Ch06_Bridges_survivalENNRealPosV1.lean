-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalENNRealPosV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:18:35.987802+00:00
-- url     : https://prove2.me/submissions/303abd0c-5285-47d2-a8c9-24acb7347d35

import Mathlib
set_option autoImplicit false
open Real MeasureTheory
open scoped ENNReal

theorem solution
    (q s : Real) : 0 < ENNReal.ofReal (Real.exp (-q * s)) := by
  apply ENNReal.ofReal_pos.mpr
  exact Real.exp_pos _
