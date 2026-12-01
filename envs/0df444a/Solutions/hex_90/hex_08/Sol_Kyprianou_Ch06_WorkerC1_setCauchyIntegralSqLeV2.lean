-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.setCauchyIntegralSqLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:13:18.771052+00:00
-- url     : https://prove2.me/submissions/e7554381-f535-4054-8ea3-6379e5bbd2e6

import Mathlib
set_option autoImplicit false
open MeasureTheory Filter
theorem solution
    {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (E : Set α) (hE : MeasurableSet E)
    (g : α → ℝ) (hg2 : Integrable (fun a => (g a) ^ 2) μ) :
    (∫ x in E, |g x| ∂μ) ^ 2 ≤ μ.real E * ∫ x, (g x) ^ 2 ∂μ := by
  have hmem : ∀ h : α → ℝ, (∀ a, 0 ≤ h a) → Integrable (fun a => (h a) ^ 2) μ →
      MemLp h (ENNReal.ofReal 2) μ := by
    intro h hh h2
    have hcmp := Real.continuous_sqrt.comp_aestronglyMeasurable h2.aestronglyMeasurable
    refine ⟨hcmp.congr (Filter.Eventually.of_forall (fun a => Real.sqrt_sq (hh a))), ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp)]
    have hto : (ENNReal.ofReal 2).toReal = 2 := ENNReal.toReal_ofReal (by norm_num)
    rw [hto]
    have hpt : ∀ a, (‖h a‖ₑ) ^ (2 : ℝ) = ENNReal.ofReal ((h a) ^ 2) := by
      intro a
      rw [Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
        Real.rpow_two, sq_abs]
    have heq : (fun a => (‖h a‖ₑ) ^ (2 : ℝ)) = fun a => ENNReal.ofReal ((h a) ^ 2) :=
      funext hpt
    rw [heq, ← ofReal_integral_eq_lintegral_ofReal h2
      (Filter.Eventually.of_forall (fun a => sq_nonneg (h a)))]
    exact ENNReal.ofReal_lt_top
  have hsq1 : ∀ x, (E.indicator (fun _ => (1 : ℝ)) x) ^ 2
      = E.indicator (fun _ => 1) x := by
    intro x
    by_cases hx : x ∈ E
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have h1 : Integrable (fun x => (E.indicator (fun _ => (1 : ℝ)) x) ^ 2) μ :=
    ((integrable_const 1).indicator hE).congr
      (Filter.Eventually.of_forall (fun x => (hsq1 x).symm))
  have hind : ∀ x, 0 ≤ E.indicator (fun _ => (1 : ℝ)) x := by
    intro x
    by_cases hx : x ∈ E
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hm1 : MemLp (E.indicator (fun _ => (1 : ℝ))) (ENNReal.ofReal 2) μ :=
    hmem _ hind h1
  have hg2a : Integrable (fun x => (|g x|) ^ 2) μ :=
    hg2.congr (Filter.Eventually.of_forall (fun x => (sq_abs (g x)).symm))
  have hmg : MemLp (fun x => |g x|) (ENNReal.ofReal 2) μ :=
    hmem _ (fun x => abs_nonneg (g x)) hg2a
  have hint : ∀ x, E.indicator (fun x => |g x|) x
      = E.indicator (fun _ => (1 : ℝ)) x * |g x| := by
    intro x
    by_cases hx : x ∈ E
    · simp [Set.indicator_of_mem hx]
    · simp [Set.indicator_of_notMem hx]
  have hset : (∫ x in E, |g x| ∂μ)
      = ∫ x, E.indicator (fun _ => (1 : ℝ)) x * |g x| ∂μ := by
    rw [← integral_indicator hE]
    exact integral_congr_ae (Filter.Eventually.of_forall hint)
  have hI1 : (∫ x, (E.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂μ) = μ.real E := by
    have hc : (∫ x, (E.indicator (fun _ => (1 : ℝ)) x) ^ 2 ∂μ)
        = ∫ x, E.indicator (fun _ => (1 : ℝ)) x ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x => hsq1 x))
    rw [hc, integral_indicator_const 1 hE, smul_eq_mul, mul_one]
  have hI2 : (∫ x, (|g x|) ^ 2 ∂μ) = ∫ x, (g x) ^ 2 ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => sq_abs (g x)))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hind)
    (Filter.Eventually.of_forall (fun x => abs_nonneg (g x))) hm1 hmg
  simp only [Real.rpow_two] at hH
  rw [hI1, hI2] at hH
  rw [hset]
  have hnn : 0 ≤ ∫ x, E.indicator (fun _ => (1 : ℝ)) x * |g x| ∂μ :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall
      (fun x => mul_nonneg (hind x) (abs_nonneg (g x))))
  have hpow := pow_le_pow_left₀ hnn hH 2
  rw [mul_pow] at hpow
  have e1 : ((μ.real E) ^ ((1 : ℝ) / 2)) ^ 2 = μ.real E := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (MeasureTheory.measureReal_nonneg)
  have e2 : ((∫ x, (g x) ^ 2 ∂μ) ^ ((1 : ℝ) / 2)) ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt
      (integral_nonneg_of_ae (Filter.Eventually.of_forall (fun a => sq_nonneg (g a))))
  rw [e1, e2] at hpow
  exact hpow
