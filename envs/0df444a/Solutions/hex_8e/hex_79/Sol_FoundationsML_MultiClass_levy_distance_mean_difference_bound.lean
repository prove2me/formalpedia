-- Prove2me | solution 1 for FoundationsML.MultiClass.levy_distance_mean_difference_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:29.311152+00:00
-- url     : https://prove2.me/submissions/b2f9de73-e747-4e53-a140-34a64f3465f4

import Mathlib
import Theorems.hex_80.hex_f5.Thm_FoundationsML_MultiClass_levy_distance_integral_difference_bound

open MeasureTheory

namespace KPLEAux

lemma cdf_mono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone fun t => μ.real (Set.Iic t) :=
  fun a b h => measureReal_mono (Set.Iic_subset_Iic.2 h) (measure_ne_top _ _)

lemma cdf_01 (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    0 ≤ μ.real (Set.Iic t) ∧ μ.real (Set.Iic t) ≤ 1 :=
  ⟨measureReal_nonneg, by
    have := measureReal_mono (μ := μ) (Set.subset_univ (Set.Iic t)) (measure_ne_top _ _)
    rwa [probReal_univ] at this⟩

/-- integration by parts: `∫ x dμ = M - ∫_{-M}^{M} F_μ` for `μ` on `[-M, M]` -/
lemma mean_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (M : ℝ) (hM : 0 ≤ M)
    (hμ : μ (Set.Icc (-M) M)ᶜ = 0) :
    ∫ x, x ∂μ = M - ∫ t in (-M)..M, μ.real (Set.Iic t) := by
  have hae : ∀ᵐ x ∂μ, x ∈ Set.Icc (-M) M := mem_ae_iff.2 hμ
  have hint : Integrable (fun x : ℝ => x + M) μ :=
    Integrable.of_bound (measurable_id.add_const M).aestronglyMeasurable (2 * M) (by
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hx.1, hx.2])
  have hnn : 0 ≤ᵐ[μ] fun x : ℝ => x + M := by
    filter_upwards [hae] with x hx
    show (0 : ℝ) ≤ x + M
    linarith [hx.1]
  have hlc := hint.integral_eq_integral_meas_lt hnn
  have hg : ∀ t : ℝ, μ.real {a : ℝ | t < a + M} = 1 - μ.real (Set.Iic (t - M)) := by
    intro t
    have : {a : ℝ | t < a + M} = (Set.Iic (t - M))ᶜ := by
      ext a; simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_Iic, not_le]
      constructor <;> intro h <;> linarith
    rw [this, measureReal_compl measurableSet_Iic, probReal_univ]
  have hzero : ∀ t ∈ Set.Ioi (0 : ℝ) \ Set.Ioc 0 (2 * M), μ.real {a : ℝ | t < a + M} = 0 := by
    intro t ht
    have ht2 : 2 * M < t := by
      rcases ht with ⟨h1, h2⟩
      simp only [Set.mem_Ioi] at h1
      simp only [Set.mem_Ioc, not_and, not_le] at h2
      exact h2 h1
    have : μ {a : ℝ | t < a + M} = 0 := measure_mono_null (fun a ha => by
      simp only [Set.mem_setOf_eq] at ha
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and, not_le]
      intro _; linarith) hμ
    simp [Measure.real, this]
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Set.Ioc_subset_Ioi_self hzero,
    ← intervalIntegral.integral_of_le (by linarith)] at hlc
  have hcdfint : IntervalIntegrable (fun t => μ.real (Set.Iic (t - M))) volume 0 (2 * M) :=
    (show Monotone fun t => μ.real (Set.Iic (t - M)) from
      fun a b h => cdf_mono μ (by linarith)).intervalIntegrable
  simp only [hg] at hlc
  rw [intervalIntegral.integral_sub intervalIntegrable_const hcdfint,
    intervalIntegral.integral_comp_sub_right (fun t => μ.real (Set.Iic t)) M,
    intervalIntegral.integral_const, smul_eq_mul] at hlc
  have e1 : (0 : ℝ) - M = -M := by ring
  have e2 : 2 * M - M = M := by ring
  rw [e1, e2] at hlc
  have hx : Integrable (fun x : ℝ => x) μ := by
    have := hint.sub (integrable_const M)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp
  rw [integral_add hx (integrable_const M), integral_const, smul_eq_mul, probReal_univ,
    one_mul] at hlc
  linarith

end KPLEAux

open KPLEAux

theorem solution (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (M : ℝ)
    (hM : 0 ≤ M) (hμ : μ (Set.Icc (-M) M)ᶜ = 0) (hν : ν (Set.Icc (-M) M)ᶜ = 0) :
    |∫ x, x ∂μ - ∫ x, x ∂ν| ≤ (2 * M + 1) *
      sInf {ε : ℝ | 0 < ε ∧ ∀ t, μ.real (Set.Iic t) ≤ ν.real (Set.Iic (t + ε)) + ε ∧
        ν.real (Set.Iic t) ≤ μ.real (Set.Iic (t + ε)) + ε} := by
  rw [mean_eq μ M hM hμ, mean_eq ν M hM hν]
  have h := FoundationsML.MultiClass.levy_distance_integral_difference_bound
    (fun t => μ.real (Set.Iic t)) (fun t => ν.real (Set.Iic t)) (cdf_mono μ) (cdf_mono ν)
    (cdf_01 μ) (cdf_01 ν) M hM
  rw [intervalIntegral.integral_sub (cdf_mono μ).intervalIntegrable (cdf_mono ν).intervalIntegrable] at h
  set a := ∫ t in (-M)..M, μ.real (Set.Iic t)
  set b := ∫ t in (-M)..M, ν.real (Set.Iic t)
  have e : M - a - (M - b) = -(a - b) := by ring
  rw [e, abs_neg]
  exact h
