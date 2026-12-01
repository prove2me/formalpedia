-- Prove2me | solution 1 for Kyprianou.Ch07.kestenConvolutionTailProductLowerBound
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:41:37.506723+00:00
-- url     : https://prove2.me/submissions/de87e94b-03c7-462d-8730-149c2e164687

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false


theorem solution  (G : Measure Real) [IsProbabilityMeasure G] (x T : Real) :
    G (Set.Ioi T) * G (Set.Ioi (x - T)) ≤
      (Kyprianou.Ch07.sumConvolution G G) (Set.Ioi x) := by
  unfold Kyprianou.Ch07.sumConvolution
  rw [Measure.map_apply (by fun_prop) measurableSet_Ioi, ← Measure.prod_prod]
  apply measure_mono
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  simp only [Set.mem_Ioi, Set.mem_preimage] at ha hb ⊢
  linarith
