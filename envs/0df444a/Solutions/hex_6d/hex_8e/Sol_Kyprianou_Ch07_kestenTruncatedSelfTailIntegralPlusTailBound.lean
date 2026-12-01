-- Prove2me | solution 1 for Kyprianou.Ch07.kestenTruncatedSelfTailIntegralPlusTailBound
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T00:47:12.55603+00:00
-- url     : https://prove2.me/submissions/60427bab-059f-4bf0-a2b4-31ca7b4b53b6

import Mathlib
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (G : Measure Real) [IsProbabilityMeasure G]
    (hSupport : G (Set.Iic (0:Real)) = 0)
    (x T : Real) (hT : 0 < T) :
    (∫⁻ a : Real in Set.Iic (x-T), G (Set.Ioi (x-a)) ∂G)
      + G (Set.Ioi x) ≤ (Kyprianou.Ch07.sumConvolution G G) (Set.Ioi x) := by
  have hconv : (Kyprianou.Ch07.sumConvolution G G) (Set.Ioi x) = ∫⁻ a, G (Set.Ioi (x - a)) ∂G := by
    unfold Kyprianou.Ch07.sumConvolution
    rw [Measure.map_apply (by fun_prop) measurableSet_Ioi,
      Measure.prod_apply (measurableSet_Ioi.preimage (by fun_prop))]
    congr 1; funext a
    congr 1; ext b; simp [sub_lt_iff_lt_add']
  have hpos : G (Set.Ioi 0) = 1 := by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, hSupport, tsub_zero]
  have hone : ∀ a ∈ Set.Ioi x, (1 : ℝ≥0∞) ≤ G (Set.Ioi (x - a)) := by
    intro a ha
    rw [← hpos]
    apply measure_mono
    intro b hb
    simp only [mem_Ioi] at ha hb ⊢; linarith
  have hdisj : Disjoint (Set.Iic (x - T)) (Set.Ioi x) := by
    rw [Set.disjoint_iff]; intro a ⟨h1, h2⟩; simp only [mem_Iic, mem_Ioi] at h1 h2; linarith
  rw [hconv]
  calc (∫⁻ a : Real in Set.Iic (x-T), G (Set.Ioi (x-a)) ∂G) + G (Set.Ioi x)
      = (∫⁻ a : Real in Set.Iic (x-T), G (Set.Ioi (x-a)) ∂G) + ∫⁻ a in Set.Ioi x, 1 ∂G := by
        rw [setLIntegral_const, one_mul]
    _ ≤ (∫⁻ a : Real in Set.Iic (x-T), G (Set.Ioi (x-a)) ∂G) +
          ∫⁻ a in Set.Ioi x, G (Set.Ioi (x - a)) ∂G := by
        exact add_le_add_right (setLIntegral_mono' measurableSet_Ioi hone) _
    _ = ∫⁻ a in Set.Iic (x - T) ∪ Set.Ioi x, G (Set.Ioi (x - a)) ∂G :=
        (lintegral_union measurableSet_Ioi hdisj).symm
    _ ≤ ∫⁻ a, G (Set.Ioi (x - a)) ∂G := setLIntegral_le_lintegral _ _
