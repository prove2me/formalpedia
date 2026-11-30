-- Prove2me | solution 1 for Kyprianou.Ch06.closedPositiveProbabilityFromCharFunSignIntegral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:13:28.799783+00:00
-- url     : https://prove2.me/submissions/7f9b262e-8885-4dfb-8cf2-07f6551ed6c6

import Theorems.hex_45.hex_1b.Thm_Kyprianou_Ch06_decayingCharFunAtomless
import Theorems.hex_60.hex_fc.Thm_Kyprianou_Ch06_dampedCharacteristicSineArctan
import Theorems.hex_b5.hex_25.Thm_Kyprianou_Ch06_undampedSignFromArctan
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hDecay : Tendsto (charFun Q) atTop (nhds (0 : ℂ)))
    (hInt : IntegrableOn (fun t : ℝ => (charFun Q t).im / t) (Ioi 0)) :
    Q (Ici (0 : ℝ)) = ENNReal.ofReal (1 / 2 +
      (∫ t in Ioi (0 : ℝ), (charFun Q t).im / t) / Real.pi) := by
  exact undampedSignFromArctan Q (decayingCharFunAtomless Q hDecay) hInt
    (dampedCharacteristicSineArctan Q hInt)
