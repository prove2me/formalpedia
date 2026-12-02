-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.zeroRateSurvivalV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:17:38.831709+00:00
-- url     : https://prove2.me/submissions/ab419118-7b5b-4836-8fbb-32b54de0114e

import Mathlib
open MeasureTheory
set_option autoImplicit false
open scoped NNReal ENNReal

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (life : Omega → WithTop NNReal)
    (q : Real)
    (hSurv : ∀ s : NNReal, P {w | (s : WithTop NNReal) < life w} =
      ENNReal.ofReal (Real.exp (-q * (s : Real))))
    (hq0 : q = 0) (s : NNReal) :
    P {w | (s : WithTop NNReal) < life w} = 1 := by
  rw [hSurv s, hq0]
  simp
