-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expSurvivalLeOneV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:11:21.672287+00:00
-- url     : https://prove2.me/submissions/62f295d1-b055-4011-8502-8aa2be570898

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (q t : Real) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-q * t)) ≤ 1 := by
  have h1 : Real.exp (-q * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hneg : -q * t ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg
      · linarith
      · exact ht
    exact hneg
  calc ENNReal.ofReal (Real.exp (-q * t))
      ≤ ENNReal.ofReal 1 := by gcongr
    _ = 1 := ENNReal.ofReal_one
