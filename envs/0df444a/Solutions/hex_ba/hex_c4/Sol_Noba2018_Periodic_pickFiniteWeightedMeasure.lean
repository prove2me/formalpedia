-- Prove2me | solution 1 for Noba2018.Periodic.pickFiniteWeightedMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:45:09.218972+00:00
-- url     : https://prove2.me/submissions/80c5cfc6-7a4d-4a12-bf20-6804eea9f347

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- Absorb the integrable rational weight into a finite measure. The resulting
kernel has uniformly bounded mass on compact subsets of its slit domain. -/
theorem solution (η : Measure ℝ) (hη : ∀ᵐ t ∂η, 0 < t)
    (a s₀ : ℝ) (ha : 0 < a) (hs : 1 ≤ s₀)
    (hI : Integrable (fun t => s₀/(t*(s₀+t)*(a+t))) η) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ (∀ᵐ t ∂μ, 0 < t) ∧
      ∀ s > 0, (∫ t, s*(1+t)/(s+t) ∂μ) = ∫ t, s/(t*(s+t)*(a+t)) ∂η := by
  let w (t : ℝ) := 1/(t*(1+t)*(a+t))
  let f (t : ℝ) := ENNReal.ofReal (w t)
  let μ := η.withDensity f
  have hw : Measurable w := by unfold w; fun_prop
  have hf : Measurable f := ENNReal.measurable_ofReal.comp hw
  have hpos : ∀ᵐ t ∂η, 0 ≤ w t := hη.mono fun t ht => by unfold w; positivity
  have hwI : Integrable w η := by
    refine hI.mono' hw.aestronglyMeasurable ?_
    filter_upwards [hη] with t ht
    have hp : 0 ≤ w t := by unfold w; positivity
    rw [Real.norm_of_nonneg hp]
    have hp₁ : 0 < t*(1+t)*(a+t) := by positivity
    have hsp : 0 < s₀ := zero_lt_one.trans_le hs
    have hp₂ : 0 < t*(s₀+t)*(a+t) := by positivity
    unfold w
    apply (div_le_div_iff₀ hp₁ hp₂).2
    have H : s₀+t ≤ s₀*(1+t) := by nlinarith [mul_nonneg (sub_nonneg.mpr hs) ht.le]
    have HM := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H ht.le) (add_nonneg ha.le ht.le)
    simpa only [one_mul, mul_left_comm, mul_assoc] using HM
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_withDensity
    ((hasFiniteIntegral_iff_ofReal hpos).1 hwI.hasFiniteIntegral).ne
  have hμ : ∀ᵐ t ∂μ, 0 < t := (withDensity_absolutelyContinuous η f).ae_le hη
  refine ⟨μ,hfin,hμ,?_⟩
  intro s hs'
  unfold μ
  rw [integral_withDensity_eq_integral_toReal_smul hf (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hη, hpos] with t ht hwt
  have hc : (f t).toReal = w t := ENNReal.toReal_ofReal hwt
  rw [hc,smul_eq_mul]
  unfold w
  field_simp [ht.ne', (add_pos zero_lt_one ht).ne', (add_pos ha ht).ne', (add_pos hs' ht).ne'] <;> ring

