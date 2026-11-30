-- Prove2me | solution 1 for LeastSquares.master_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:43:03.331696+00:00
-- url     : https://prove2.me/submissions/d6cee912-e872-4faa-ba15-2f8c747d1501

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Theorems.hex_aa.hex_72.Thm_LeastSquares_bad_event_probability_bound
import Theorems.hex_a1.hex_b4.Thm_LeastSquares_goodEvent_implies_process_bound
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_44.hex_58.Thm_LeastSquares_basic_inequality
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg
import Theorems.hex_b2.hex_50.Thm_LeastSquares_mem_shiftedClass_of_mem
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (M : RegressionModel n X) (F : Set (X → ℝ))
    (hF_star : M.f_star ∈ F)
    -- δ_star is the critical radius for the shifted class
    (δ_star : ℝ) (hδ : 0 < δ_star)
    (hCI : satisfiesCriticalInequality n M.σ δ_star (shiftedClass F M.f_star) M.x)
    (hH_star : IsStarShaped (shiftedClass F M.f_star))
    -- t ≥ δ_star
    (t : ℝ) (ht : δ_star ≤ t)
    -- Least squares estimator (depends on noise realization w)
    (f_hat : (Fin n → ℝ) → (X → ℝ))
    (hf_hat : ∀ w, isLeastSquaresEstimator (M.response w) F M.x (f_hat w))
    -- Technical hypotheses for the probability bound
    (hne : (empiricalSphere n (shiftedClass F M.f_star) (Real.sqrt (t * δ_star)) M.x).Nonempty)
    (hint_u : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass F M.f_star)
        (Real.sqrt (t * δ_star)) M.x, |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n))
    (hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall (shiftedClass F M.f_star) δ_star M.x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|) (stdGaussianPi n))
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall (shiftedClass F M.f_star)
        (Real.sqrt (t * δ_star)) M.x, y = |(n : ℝ)⁻¹ * ∑ i, w i * h (M.x i)|}) :
    (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
        16 * t * δ_star}).toReal ≥
      1 - exp (-n * t * δ_star / (2 * M.σ^2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ht_pos : 0 < t := lt_of_lt_of_le hδ ht
  have htδ_pos : 0 < t * δ_star := mul_pos ht_pos hδ
  have hsqrt_pos : 0 < Real.sqrt (t * δ_star) := Real.sqrt_pos.mpr htδ_pos

  set u := Real.sqrt (t * δ_star) with hu_def
  set H := shiftedClass F M.f_star with hH_def

  -- δ_star ≤ u when t ≥ δ_star and δ_star > 0
  have hδu : δ_star ≤ u := by
    rw [hu_def]
    have h_sq : δ_star^2 ≤ t * δ_star := by nlinarith
    calc δ_star = Real.sqrt (δ_star^2) := (Real.sqrt_sq (le_of_lt hδ)).symm
      _ ≤ Real.sqrt (t * δ_star) := Real.sqrt_le_sqrt h_sq

  -- Probability of bad event
  have h_bad := bad_event_probability_bound hn M.hσ_pos hδ hsqrt_pos hδu H hH_star M.x hCI
      hne hint_u hint_δ hbdd

  -- Simplify the exponent: -n * u² / (2σ²) = -n * tδ* / (2σ²)
  have h_exp_eq : -n * u^2 / (2 * M.σ^2) = -n * t * δ_star / (2 * M.σ^2) := by
    rw [hu_def, Real.sq_sqrt (le_of_lt htδ_pos)]
    ring

  -- The good event implies the bound
  have h_good_implies : goodEvent n M.σ H t δ_star M.x ⊆
      {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤ 16 * t * δ_star} := by
    intro w hw
    simp only [Set.mem_setOf_eq]
    -- Set Δ = f_hat - f_star
    set Δ := fun i => f_hat w (M.x i) - M.f_star (M.x i) with hΔ_def
    set norm_Δ := empiricalNorm n Δ with hnorm_def

    -- Case analysis on ‖Δ‖_n
    by_cases hcase : norm_Δ ≤ u
    · -- Case 1: ‖Δ‖_n ≤ √(tδ*)
      calc norm_Δ^2 ≤ u^2 := sq_le_sq' (by linarith [empiricalNorm_nonneg n Δ]) hcase
        _ = t * δ_star := Real.sq_sqrt (le_of_lt htδ_pos)
        _ ≤ 16 * t * δ_star := by linarith [htδ_pos]
    · -- Case 2: ‖Δ‖_n > √(tδ*)
      push Not at hcase
      -- Δ = f_hat - f_star is in the shifted class
      have hΔ_in_H : (fun y => f_hat w y - M.f_star y) ∈ H := by
        rw [hH_def]
        exact mem_shiftedClass_of_mem (hf_hat w).1
      -- Δ is in the outer region
      have hΔ_outer : (fun y => f_hat w y - M.f_star y) ∈ empiricalOuterRegion n H u M.x := by
        constructor
        · exact hΔ_in_H
        · simp only [hnorm_def, hΔ_def] at hcase
          exact le_of_lt hcase

      -- Use the good event bound
      have h_process_bound := goodEvent_implies_process_bound hw (fun y => f_hat w y - M.f_star y) hΔ_outer

      -- Use basic inequality
      have h_basic := basic_inequality hn M F (f_hat w) w (hf_hat w) hF_star

      have h_norm_pos : 0 < norm_Δ := lt_trans hsqrt_pos hcase

      -- From h_process_bound, adjusting for the σ factor
      have h1 : M.σ / ↑n * ∑ i : Fin n, w i * (f_hat w (M.x i) - M.f_star (M.x i)) ≤
          2 * norm_Δ * u := by
        have h_abs := h_process_bound
        -- |σ/n Σ wᵢΔᵢ| < 2‖Δ‖_n u
        calc M.σ / ↑n * ∑ i, w i * (f_hat w (M.x i) - M.f_star (M.x i))
            ≤ |M.σ / ↑n * ∑ i, w i * (f_hat w (M.x i) - M.f_star (M.x i))| := le_abs_self _
          _ ≤ 2 * empiricalNorm n (fun i => (fun y => f_hat w y - M.f_star y) (M.x i)) * u := le_of_lt h_abs
          _ = 2 * norm_Δ * u := by simp only [hnorm_def, hΔ_def]

      -- From basic inequality: (1/2)‖Δ‖_n² ≤ (σ/n) Σ wᵢΔᵢ
      have h2 : (1 / 2) * norm_Δ^2 ≤ 2 * norm_Δ * u := by
        calc (1 / 2) * norm_Δ^2
            = (1 / 2) * (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 := by
              simp only [hnorm_def, hΔ_def]
          _ ≤ M.σ / ↑n * ∑ i : Fin n, w i * (f_hat w (M.x i) - M.f_star (M.x i)) := h_basic
          _ ≤ 2 * norm_Δ * u := h1

      -- Simplify: ‖Δ‖_n² ≤ 4‖Δ‖_n u, so ‖Δ‖_n ≤ 4u (since ‖Δ‖_n > 0)
      have h3 : norm_Δ ≤ 4 * u := by
        have h := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
        simp only [mul_assoc] at h
        have h' : norm_Δ^2 ≤ 4 * norm_Δ * u := by linarith
        have h'' : norm_Δ^2 = norm_Δ * norm_Δ := sq norm_Δ
        rw [h''] at h'
        have h''' : norm_Δ * norm_Δ ≤ 4 * u * norm_Δ := by linarith
        have h4 := le_of_mul_le_mul_right h''' h_norm_pos
        linarith

      -- Final bound: ‖Δ‖_n² ≤ 16 u² = 16 tδ*
      calc norm_Δ^2 ≤ (4 * u)^2 := sq_le_sq' (by linarith [empiricalNorm_nonneg n Δ]) h3
        _ = 16 * u^2 := by ring
        _ = 16 * (t * δ_star) := by rw [Real.sq_sqrt (le_of_lt htδ_pos)]
        _ = 16 * t * δ_star := by ring

  -- Probability bound
  have h_prob : (stdGaussianPi n (goodEvent n M.σ H t δ_star M.x)).toReal ≥
      1 - exp (-n * t * δ_star / (2 * M.σ^2)) := by
    haveI : IsProbabilityMeasure (stdGaussianPi n) := stdGaussianPi_isProbabilityMeasure
    -- Good event is complement of bad event
    have h_good_bad : goodEvent n M.σ H t δ_star M.x = (badEvent n M.σ H u M.x)ᶜ := rfl
    -- P(good) = 1 - P(bad) for any set (using ENNReal arithmetic)
    have h_compl : (stdGaussianPi n (goodEvent n M.σ H t δ_star M.x)).toReal ≥
        1 - (stdGaussianPi n (badEvent n M.σ H u M.x)).toReal := by
      rw [h_good_bad]
      have h_le_one : stdGaussianPi n (badEvent n M.σ H u M.x) ≤ 1 := prob_le_one
      have h_bad_ne_top : stdGaussianPi n (badEvent n M.σ H u M.x) ≠ ⊤ :=
        measure_ne_top _ _
      -- μ(Aᶜ) ≥ 1 - μ(A) is equivalent to μ(A) + μ(Aᶜ) ≥ 1
      have h_add : stdGaussianPi n (badEvent n M.σ H u M.x ∪ (badEvent n M.σ H u M.x)ᶜ) ≤
          stdGaussianPi n (badEvent n M.σ H u M.x) + stdGaussianPi n (badEvent n M.σ H u M.x)ᶜ :=
        measure_union_le _ _
      have h_univ : Set.univ ⊆ (badEvent n M.σ H u M.x) ∪ (badEvent n M.σ H u M.x)ᶜ := by
        intro x _
        simp only [Set.mem_union, Set.mem_compl_iff]
        exact Classical.em _
      have h_ge_one : 1 ≤ stdGaussianPi n (badEvent n M.σ H u M.x) +
          stdGaussianPi n (badEvent n M.σ H u M.x)ᶜ :=
        le_trans (le_trans (le_of_eq measure_univ.symm) (measure_mono h_univ)) h_add
      -- Convert to toReal
      have h_compl_ne_top : stdGaussianPi n (badEvent n M.σ H u M.x)ᶜ ≠ ⊤ :=
        measure_ne_top _ _
      rw [ge_iff_le, sub_le_iff_le_add, add_comm, ← ENNReal.toReal_add h_bad_ne_top h_compl_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h_bad_ne_top, h_compl_ne_top⟩) h_ge_one
    calc (stdGaussianPi n (goodEvent n M.σ H t δ_star M.x)).toReal
        ≥ 1 - (stdGaussianPi n (badEvent n M.σ H u M.x)).toReal := h_compl
      _ ≥ 1 - exp (-n * t * δ_star / (2 * M.σ^2)) := by
        have h := h_bad
        rw [hu_def, h_exp_eq] at h
        linarith

  calc (stdGaussianPi n {w | (empiricalNorm n (fun i => f_hat w (M.x i) - M.f_star (M.x i)))^2 ≤
        16 * t * δ_star}).toReal
      ≥ (stdGaussianPi n (goodEvent n M.σ H t δ_star M.x)).toReal := by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        exact measure_mono h_good_implies
    _ ≥ 1 - exp (-n * t * δ_star / (2 * M.σ^2)) := h_prob
end LeastSquares
