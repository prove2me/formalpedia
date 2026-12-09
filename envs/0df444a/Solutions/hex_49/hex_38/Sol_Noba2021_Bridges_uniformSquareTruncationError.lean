-- Prove2me | solution 1 for Noba2021.Bridges.uniformSquareTruncationError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:29:12.807737+00:00
-- url     : https://prove2.me/submissions/7b7cb876-e051-45de-b24e-7f51c6eca06f

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ) (hf : Measurable f) (hn : ∀ x, 0≤f x) (hi : Integrable f μ)
    (B : ℝ≥0∞) (hB : B<⊤)
    (h : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ)≤B)
    (M : ℝ) (hM : 0<M) :
    |(∫ x, f x ∂μ)-(∫ x, min (f x) M ∂μ)|≤B.toReal/M := by
  let g (x : ℝ) := min (f x) M
  have hg (x : ℝ) : 0≤g x := le_min (hn _) hM.le
  have hG : Integrable g μ := (integrable_const M).mono'
    (hf.min measurable_const).aestronglyMeasurable
    (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (hg x)]; exact min_le_right ..))
  have hQ : Integrable (fun x => (f x)^2) μ := by
    refine ⟨(hf.pow_const 2).aestronglyMeasurable,?_⟩
    change (∫⁻ x, ‖(f x)^2‖ₑ ∂μ)<⊤
    simp_rw [← ofReal_norm,Real.norm_eq_abs,show ∀ x : ℝ, |(f x)^2|=(f x)^2 from fun x => abs_of_nonneg (sq_nonneg _)]
    exact h.trans_lt hB
  have hA (x : ℝ) : 0≤f x-g x := sub_nonneg.mpr (min_le_left ..)
  have hD (x : ℝ) : f x-g x≤ M⁻¹*(f x)^2 := by
    rcases le_or_gt (f x) M with hle|hlt
    · simpa [g,min_eq_left hle] using mul_nonneg (inv_nonneg.mpr hM.le) (sq_nonneg (f x))
    · have hSq : f x≤M⁻¹*(f x)^2 := by
        have hmul := mul_le_mul_of_nonneg_right hlt.le (hn x)
        have h' : (f x)*M ≤ (f x)^2 := by nlinarith
        simpa [div_eq_mul_inv,mul_comm] using (le_div_iff₀ hM).mpr h'
      exact (sub_le_self _ (hg x)).trans hSq
  have h0 := integral_nonneg (μ:=μ) (f:=fun x => f x-g x) hA
  have h1 := integral_mono (hi.sub hG) (hQ.const_mul M⁻¹) hD
  change (∫ x, f x-g x ∂μ)≤∫ x,M⁻¹*(f x)^2 ∂μ at h1
  rw [integral_sub hi hG,integral_const_mul] at h1
  rw [integral_sub hi hG] at h0
  rw [show (fun x => min (f x) M)=g from rfl,abs_of_nonneg h0]
  have hQ' : (∫ x,(f x)^2 ∂μ)≤B.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg (f x)) hQ.aestronglyMeasurable]
    exact ENNReal.toReal_mono hB.ne h
  exact h1.trans (by simpa [div_eq_mul_inv,mul_comm] using
    mul_le_mul_of_nonneg_left hQ' (inv_nonneg.mpr hM.le))
