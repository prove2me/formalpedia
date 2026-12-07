-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.weighted_integrals_from_set_integrals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T16:16:50.597598+00:00
-- url     : https://prove2.me/submissions/7bad08f4-18d3-4d82-8431-9a034d538ead

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

theorem solution {Ω : Type*} [m : MeasurableSpace Ω]
    (P : Measure Ω) (m₀ : MeasurableSpace Ω) (h₀ : m₀ ≤ m)
    (U V W : Ω → ℝ≥0∞) (hU : @Measurable Ω _ m _ U) (hV : @Measurable Ω _ m _ V)
    (hW : @Measurable Ω _ m₀ _ W)
    (hEq : ∀ B : Set Ω, MeasurableSet[m₀] B → (∫⁻ w in B, U w ∂P) = ∫⁻ w in B, V w ∂P)
    (A : Set Ω) (hA : MeasurableSet[m₀] A) :
    (∫⁻ w in A, W w * U w ∂P) = ∫⁻ w in A, W w * V w ∂P := by
  have hT : (P.withDensity U).trim h₀ = (P.withDensity V).trim h₀ := by
    refine @Measure.ext Ω m₀ _ _ ?_
    intro B hB
    rw [trim_measurableSet_eq h₀ hB,trim_measurableSet_eq h₀ hB,
      withDensity_apply _ (h₀ B hB),withDensity_apply _ (h₀ B hB)]
    exact hEq B hB
  let F := A.indicator W
  have hF : Measurable[m₀] F := hW.indicator hA
  have hFm : @Measurable Ω ℝ≥0∞ m _ F := hF.mono h₀ le_rfl
  have H : (∫⁻ w, F w ∂P.withDensity U) = ∫⁻ w, F w ∂P.withDensity V := by
    rw [← lintegral_trim h₀ hF, hT,lintegral_trim h₀ hF]
  rw [lintegral_withDensity_eq_lintegral_mul P hU hFm,lintegral_withDensity_eq_lintegral_mul P hV hFm] at H
  change (∫⁻ w, U w * A.indicator W w ∂P) = ∫⁻ w, V w * A.indicator W w ∂P at H
  simp_rw [← indicator_mul_right] at H
  simpa [lintegral_indicator (h₀ A hA),mul_comm] using H
