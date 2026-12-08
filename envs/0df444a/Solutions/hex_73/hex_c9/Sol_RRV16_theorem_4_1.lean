-- Prove2me | solution 1 for RRV16.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @madhavs
-- created : 2026-12-08T19:08:13.359578+00:00
-- url     : https://prove2.me/submissions/ad7640e3-d82f-40ce-903b-a687fb11a0a7

import Mathlib

open MeasureTheory
open scoped ENNReal

private theorem rrv_gauss_mix (a b β : ℝ) (hβ : 0 < β) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β/2)*t^2)) *
      ENNReal.ofReal (Real.exp (t*a - t^2/2*b^2))) =
      ENNReal.ofReal (Real.sqrt (β / (b^2+β)) * Real.exp (a^2/(2*(b^2+β)))) := by
  let s := b^2 + β
  have hs : 0 < s := add_pos_of_nonneg_of_pos (sq_nonneg b) hβ
  let c := Real.sqrt (β / (2 * Real.pi)) * Real.exp (a^2/(2*s))
  let g (x : ℝ) := Real.exp (-(s/2)*x^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (half_pos hs)
  have hcg : Integrable (fun t : ℝ => c * g (t-a/s)) := (hg.comp_sub_right (a/s)).const_mul c
  have cn : 0 ≤ c := by dsimp [c]; positivity
  have hpos : 0 ≤ᵐ[volume] (fun t : ℝ => c * g (t-a/s)) :=
    Filter.Eventually.of_forall (fun t => mul_nonneg cn (Real.exp_pos _).le)
  have hcombine (t : ℝ) : ENNReal.ofReal (Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β/2)*t^2)) *
      ENNReal.ofReal (Real.exp (t*a - t^2/2*b^2)) = ENNReal.ofReal (c * g (t-a/s)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold c g
    congr 1
    rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp [hs.ne']
    dsimp [s]
    ring
  simp_rw [hcombine]
  rw [← ofReal_integral_eq_lintegral_ofReal hcg hpos, integral_const_mul,
    integral_sub_right_eq_self g (a/s)]
  change ENNReal.ofReal (c * (∫ t : ℝ, Real.exp (-(s/2)*t^2))) = _
  rw [integral_gaussian]
  have hroot : Real.sqrt (β/(2*Real.pi)) * Real.sqrt (Real.pi / (s/2)) =
      Real.sqrt (β/s) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [hs.ne', Real.pi_ne_zero]
  unfold c
  rw [mul_right_comm, hroot]

private theorem rrv_mixture_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Ω → ℝ) (hA : Measurable A) (hB : Measurable B)
    (hint : ∀ u : ℝ, Integrable (fun ω => Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2)) μ)
    (hcanonical : ∀ u : ℝ,
      (∫ ω, Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2) ∂μ) ≤ 1)
    (β : ℝ) (hβ : 0 < β)
    (hmix : ∀ a b : ℝ,
      (∫⁻ t : ℝ, ENNReal.ofReal (Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β/2)*t^2)) *
        ENNReal.ofReal (Real.exp (t*a - t^2/2*b^2))) =
        ENNReal.ofReal (Real.sqrt (β / (b^2+β)) * Real.exp (a^2/(2*(b^2+β))))) :
    (∫⁻ ω, ENNReal.ofReal (Real.sqrt (β / (B ω ^ 2 + β)) *
      Real.exp (A ω ^ 2 / (2 * (B ω ^ 2 + β)))) ∂μ) ≤ 1 := by
  let ρ (t : ℝ) := ENNReal.ofReal (Real.sqrt (β / (2 * Real.pi)) * Real.exp (-(β/2)*t^2))
  let F (t : ℝ) (ω : Ω) := Real.exp (t * A ω - t ^ 2 / 2 * B ω ^ 2)
  have hnorm : (∫⁻ t : ℝ, ρ t) = 1 := by simpa [ρ, hβ.ne'] using hmix 0 0
  have hbound (t : ℝ) : (∫⁻ ω, ENNReal.ofReal (F t ω) ∂μ) ≤ 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint t)
      (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le)), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hcanonical t)
  have hmeas : Measurable (fun z : Ω × ℝ => ρ z.2 * ENNReal.ofReal (F z.2 z.1)) := by
    unfold ρ F
    fun_prop
  calc
    _ = ∫⁻ ω, ∫⁻ t : ℝ, ρ t * ENNReal.ofReal (F t ω) ∂volume ∂μ := by
      apply lintegral_congr
      intro ω
      exact (hmix (A ω) (B ω)).symm
    _ = ∫⁻ t : ℝ, ∫⁻ ω, ρ t * ENNReal.ofReal (F t ω) ∂μ := by
      apply lintegral_lintegral_swap
      exact hmeas.aemeasurable
    _ ≤ ∫⁻ t : ℝ, ρ t := by
      apply lintegral_mono
      intro t
      change (∫⁻ ω, ρ t * ENNReal.ofReal (F t ω) ∂μ) ≤ ρ t
      have hf : Measurable (fun ω => ENNReal.ofReal (F t ω)) := by unfold F; fun_prop
      rw [lintegral_const_mul (ρ t) hf]
      exact (mul_le_mul_right (hbound t) (ρ t)).trans_eq (mul_one _)
    _ = 1 := hnorm

private theorem rrv_tail_implies_large_mix (a b δ β : ℝ)
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / Real.exp 1) (hβ : 0 < β)
    (h : Real.sqrt ((b ^ 2 + β) * (2 + Real.log (b ^ 2 / β + 1)) *
      Real.log (1 / δ)) ≤ |a|) :
    1 / δ ≤ Real.sqrt (β / (b ^ 2 + β)) * Real.exp (a ^ 2 / (2 * (b ^ 2 + β))) := by
  let d := b ^ 2 + β
  let r := b ^ 2 / β + 1
  let ℓ := Real.log (1 / δ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : 1 ≤ r := by dsimp [r]; linarith [div_nonneg (sq_nonneg b) hβ.le]
  have hlog := Real.log_nonneg hr
  have hℓ : 1 ≤ ℓ := by
    apply (Real.le_log_iff_exp_le (div_pos zero_lt_one hδ)).mpr
    apply (le_div_iff₀ hδ).mpr
    linarith [(le_div_iff₀ (Real.exp_pos 1)).mp hδmax]
  have hsq := (Real.sqrt_le_iff.mp h).2
  rw [sq_abs] at hsq
  have hratio : (2 + Real.log r) * ℓ ≤ a ^ 2 / d :=
    (le_div_iff₀ hd).mpr (by change d * (2 + Real.log r) * ℓ ≤ a ^ 2 at hsq; linarith only [hsq])
  have hneglog : Real.log (β / d) = -Real.log r := by
    rw [← Real.log_inv]
    congr 1
    dsimp [r, d]
    rw [inv_eq_one_div]
    field_simp
  change 1 / δ ≤ Real.sqrt (β / d) * Real.exp (a ^ 2 / (2 * d))
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (Real.sqrt_pos.2 (div_pos hβ hd)).ne' (Real.exp_pos _).ne',
    Real.log_sqrt (div_pos hβ hd).le, Real.log_exp, hneglog]
  change ℓ ≤ -Real.log r / 2 + a ^ 2 / (2 * d)
  rw [show a ^ 2 / (2 * d) = (a ^ 2 / d) / 2 by rw [div_div, mul_comm d]]
  nlinarith [mul_nonneg hlog (sub_nonneg.mpr hℓ)]

private theorem rrv_mix_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Ω → ℝ) (hA : Measurable A) (hB : Measurable B)
    (δ β : ℝ) (hδ : 0 < δ) (hδmax : δ ≤ 1 / Real.exp 1) (hβ : 0 < β)
    (hmix : (∫⁻ ω, ENNReal.ofReal (Real.sqrt (β / (B ω ^ 2 + β)) *
      Real.exp (A ω ^ 2 / (2 * (B ω ^ 2 + β)))) ∂μ) ≤ 1) :
    μ.real {ω | Real.sqrt ((B ω ^ 2 + β) * (2 + Real.log (B ω ^ 2 / β + 1)) *
      Real.log (1 / δ)) ≤ |A ω|} ≤ δ := by
  let Z (ω : Ω) := ENNReal.ofReal (Real.sqrt (β / (B ω ^ 2 + β)) *
    Real.exp (A ω ^ 2 / (2 * (B ω ^ 2 + β))))
  have hm : Measurable Z := by dsimp [Z]; fun_prop
  have hd' : 0 < 1 / δ := by positivity
  have hmkv := meas_ge_le_lintegral_div (μ := μ) hm.aemeasurable
    (ENNReal.ofReal_pos.mpr hd').ne' ENNReal.ofReal_ne_top
  have hbound : μ {ω | Real.sqrt ((B ω ^ 2 + β) * (2 + Real.log (B ω ^ 2 / β + 1)) *
      Real.log (1 / δ)) ≤ |A ω|} ≤ ENNReal.ofReal δ := by
    calc
      _ ≤ μ {ω | ENNReal.ofReal (1 / δ) ≤ Z ω} := by
        apply measure_mono
        intro ω hω
        exact ENNReal.ofReal_le_ofReal (rrv_tail_implies_large_mix _ _ _ _ hδ hδmax hβ hω)
      _ ≤ _ := hmkv
      _ ≤ 1 / ENNReal.ofReal (1 / δ) := by
        change (∫⁻ ω, Z ω ∂μ) / _ ≤ _
        gcongr
      _ = _ := by rw [ENNReal.ofReal_div_of_pos hδ, ENNReal.ofReal_one]; simp
  simpa [measureReal_def, ENNReal.toReal_ofReal hδ.le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A B : Ω → ℝ) (hA : Measurable A) (hB : Measurable B)
    (_hBpos : ∀ᵐ ω ∂μ, 0 < B ω)
    (hint : ∀ u : ℝ, Integrable (fun ω => Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2)) μ)
    (hcanonical : ∀ u : ℝ,
      (∫ ω, Real.exp (u * A ω - u ^ 2 / 2 * B ω ^ 2) ∂μ) ≤ 1)
    (δ β : ℝ) (hδ : 0 < δ) (hδmax : δ ≤ 1 / Real.exp 1) (hβ : 0 < β) :
    μ.real {ω | Real.sqrt ((B ω ^ 2 + β) * (2 + Real.log (B ω ^ 2 / β + 1)) *
      Real.log (1 / δ)) ≤ |A ω|} ≤ δ := by
  have hmixed := rrv_mixture_expectation μ A B hA hB hint hcanonical β hβ
    (fun a b => rrv_gauss_mix a b β hβ)
  exact rrv_mix_tail μ A B hA hB δ β hδ hδmax hβ hmixed
