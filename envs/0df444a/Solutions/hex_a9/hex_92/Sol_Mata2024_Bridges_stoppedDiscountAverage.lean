-- Prove2me | solution 1 for Mata2024.Bridges.stoppedDiscountAverage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:37:18.339768+00:00
-- url     : https://prove2.me/submissions/f073ff71-fbb6-477b-bdbb-e05be820634f

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (hν : ∀ᵐ s ∂ν, 0 ≤ s) (q r : ℝ)
    (hμ : ∀ s ≥ 0, μ (Ioi s) = ENNReal.ofReal (Real.exp (-r*s))) :
    (∫⁻ a, (∫⁻ s in Ico (0:ℝ) a, ENNReal.ofReal (Real.exp (-q*s)) ∂ν) ∂μ) =
      ∫⁻ s, ENNReal.ofReal (Real.exp (-(q+r)*s)) ∂ν := by
  let Q (c t : ℝ) := ENNReal.ofReal (Real.exp (-c*t))
  have hQ (c : ℝ) : Measurable (Q c) := ENNReal.measurable_ofReal.comp
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  let H (z : ℝ×ℝ) := if 0 ≤ z.2 ∧ z.2 < z.1 then Q q z.2 else 0
  have hmH : Measurable H := Measurable.ite
    ((measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)) ((hQ _).comp measurable_snd) measurable_const
  have h₁ (a : ℝ) : (∫⁻ s,H (a,s) ∂ν) = ∫⁻ s in Ico (0:ℝ) a,Q q s ∂ν := by
    have hI (s : ℝ) : H (a,s) = (Ico (0:ℝ) a).indicator (Q q) s := by
      simp [H,indicator_apply,mem_Ico]
    simp_rw [hI]
    rw [lintegral_indicator measurableSet_Ico]
  have h₂ (s : ℝ) (hs : 0 ≤ s) : (∫⁻ a,H (a,s) ∂μ) = Q (q+r) s := by
    have Hs (a : ℝ) : H (a,s) = (Ioi s).indicator (fun _ => Q q s) a := by
      simp [H,hs,indicator_apply,mem_Ioi]
    simp_rw [Hs]
    rw [lintegral_indicator measurableSet_Ioi,lintegral_const, Measure.restrict_apply_univ,hμ s hs]
    have he : -(q+r)*s = -q*s + -r*s := by ring
    simp only [Q,he,Real.exp_add,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  calc
    _ = ∫⁻ a,(∫⁻ s,H (a,s) ∂ν) ∂μ := lintegral_congr_ae (Eventually.of_forall (fun a => (h₁ a).symm))
    _ = _ := by
      rw [lintegral_lintegral_swap hmH.aemeasurable]
      exact lintegral_congr_ae (hν.mono h₂)
