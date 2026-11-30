-- Prove2me | solution 1 for LeastSquares.bad_event_probability_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:41:53.479395+00:00
-- url     : https://prove2.me/submissions/9ea06780-23af-4c6c-812b-1c0eeb16c03c

import Definitions.hex_ea.hex_ec.Def_SLT_LeastSquares_BasicInequality
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_45.hex_dc.Def_SLT_LeastSquares_CriticalRadius
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Theorems.hex_e3.hex_1a.Thm_LeastSquares_Z_supremum_lipschitz
import Theorems.hex_31.hex_5a.Thm_LeastSquares_sphere_bddAbove_with_sigma
import Theorems.hex_0a.hex_3b.Thm_LeastSquares_Z_expectation_bound
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_2b.hex_3b.Thm_GaussianLipConcen_gaussian_lipschitz_concentration_one_sided
import Theorems.hex_4e.hex_8b.Thm_GaussianMeasure_integral_stdGaussianE_eq
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_b2.hex_be.Thm_LeastSquares_empiricalNorm_nonneg
import Theorems.hex_8e.hex_1b.Thm_LeastSquares_empiricalNorm_sq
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
theorem _root_.solution (hn : 0 < n) {σ δ_star u : ℝ}
    (hσ : 0 < σ) (hδ : 0 < δ_star) (hu : 0 < u) (hδu : δ_star ≤ u)
    (H : Set (X → ℝ)) (hH : IsStarShaped H) (x : Fin n → X)
    (hCI : satisfiesCriticalInequality n σ δ_star H x)
    -- Technical hypotheses
    (hne : (empiricalSphere n H u x).Nonempty)
    (hint_u : Integrable (fun w => ⨆ h ∈ localizedBall H u x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hint_δ : Integrable (fun w => ⨆ h ∈ localizedBall H δ_star x,
        |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|) (stdGaussianPi n))
    (hbdd : ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall H u x,
        y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|}) :
    (stdGaussianPi n (badEvent n σ H u x)).toReal ≤ exp (-n * u^2 / (2 * σ^2)) := by
  -- The bad event is contained in {Z(u) ≥ 2u²}
  -- Which is contained in {Z(u) - E[Z(u)] ≥ u²} since E[Z(u)] ≤ uδ* ≤ u²
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL : 0 < σ * u / Real.sqrt n := by positivity

  -- First, bound bad event by Z(u) ≥ 2u²
  have h_subset : badEvent n σ H u x ⊆ {w | 2 * u^2 ≤ Z_supremum n σ H u x w} := by
    intro w hw
    simp only [Set.mem_setOf_eq]
    obtain ⟨g, hg_mem, hg_bound⟩ := hw
    -- g ∈ outer region means ‖g‖_n ≥ u
    have hg_norm : u ≤ empiricalNorm n (fun i => g (x i)) := hg_mem.2
    -- The bound gives |...| ≥ 2 ‖g‖_n u ≥ 2u²
    have h1 : 2 * empiricalNorm n (fun i => g (x i)) * u ≥ 2 * u * u := by
      nlinarith [empiricalNorm_nonneg n (fun i => g (x i))]
    have h2 : 2 * u^2 ≤ |σ / n * ∑ i, w i * g (x i)| := by
      calc 2 * u^2 = 2 * u * u := by ring
        _ ≤ 2 * empiricalNorm n (fun i => g (x i)) * u := h1
        _ ≤ |σ / n * ∑ i, w i * g (x i)| := hg_bound
    -- Z(u) is sup over sphere with norm = u
    -- But we need to relate to g which may have norm > u
    -- For star-shaped H, we can scale g down to the sphere
    -- Let t = ‖g‖_n and α = u/t ∈ (0,1], then g' = α • g is on the sphere
    set t := empiricalNorm n (fun i => g (x i)) with ht_def
    have ht_pos : 0 < t := lt_of_lt_of_le hu hg_norm
    set α := u / t with hα_def
    have hα_pos : 0 < α := div_pos hu ht_pos
    have hα_le_one : α ≤ 1 := (div_le_one ht_pos).mpr hg_norm
    -- g' = α • g is in H by star-shapedness
    set g' := fun y => α * g y with hg'_def
    have hg_in_H : g ∈ H := hg_mem.1
    have hg'_in_H : g' ∈ H := by
      have hsmul : (α • g) ∈ H := hH.2 g hg_in_H α (le_of_lt hα_pos) hα_le_one
      exact hsmul
    -- ‖g'‖_n = u
    have hg'_norm : empiricalNorm n (fun i => g' (x i)) = u := by
      unfold empiricalNorm
      have h_sum : ∑ k, (g' (x k))^2 = α^2 * ∑ k, (g (x k))^2 := by
        simp only [hg'_def, mul_pow]
        rw [Finset.mul_sum]
      have ht_sq : (n : ℝ)⁻¹ * ∑ k, (g (x k))^2 = t^2 :=
        (empiricalNorm_sq n (fun i => g (x i))).symm
      calc Real.sqrt ((n : ℝ)⁻¹ * ∑ k, (g' (x k))^2)
          = Real.sqrt ((n : ℝ)⁻¹ * (α^2 * ∑ k, (g (x k))^2)) := by rw [h_sum]
        _ = Real.sqrt (α^2 * ((n : ℝ)⁻¹ * ∑ k, (g (x k))^2)) := by ring_nf
        _ = Real.sqrt (α^2 * t^2) := by rw [ht_sq]
        _ = Real.sqrt ((α * t)^2) := by ring_nf
        _ = |α * t| := Real.sqrt_sq_eq_abs (α * t)
        _ = α * t := abs_of_pos (mul_pos hα_pos ht_pos)
        _ = (u / t) * t := by rw [hα_def]
        _ = u := by field_simp
    -- g' is on the sphere
    have hg'_sphere : g' ∈ empiricalSphere n H u x := ⟨hg'_in_H, hg'_norm⟩
    -- The sum scales: ∑ w_i g'(x_i) = α * ∑ w_i g(x_i)
    have h_sum_scale : ∑ i, w i * g' (x i) = α * ∑ i, w i * g (x i) := by
      simp only [hg'_def]
      have h_each : ∀ i, w i * (α * g (x i)) = α * (w i * g (x i)) := fun i => by ring
      simp_rw [h_each, ← Finset.mul_sum]
    -- |σ/n * ∑ w_i g'(x_i)| = α * |σ/n * ∑ w_i g(x_i)| ≥ α * 2tu = 2u²
    have h_scaled_bound : |σ / n * ∑ i, w i * g' (x i)| ≥ 2 * u^2 := by
      rw [h_sum_scale]
      have h_eq : σ / n * (α * ∑ i, w i * g (x i)) = α * (σ / n * ∑ i, w i * g (x i)) := by ring
      rw [h_eq, abs_mul, abs_of_pos hα_pos]
      calc α * |σ / n * ∑ i, w i * g (x i)| ≥ α * (2 * t * u) := by
            apply mul_le_mul_of_nonneg_left hg_bound (le_of_lt hα_pos)
        _ = (u / t) * (2 * t * u) := by rw [hα_def]
        _ = 2 * u^2 := by field_simp
    -- Z(u) ≥ |σ/n * ∑ w_i g'(x_i)| since g' is on the sphere
    unfold Z_supremum
    calc 2 * u^2 ≤ |σ / n * ∑ i, w i * g' (x i)| := h_scaled_bound
      _ ≤ ⨆ h ∈ empiricalSphere n H u x, |σ / n * ∑ i, w i * h (x i)| := by
          apply le_csSup
          · -- BddAbove
            use |σ| * u * Real.sqrt (∑ i, (w i)^2) / Real.sqrt n + 1
            intro y hy
            simp only [Set.mem_range] at hy
            obtain ⟨h, rfl⟩ := hy
            by_cases hh : h ∈ empiricalSphere n H u x
            · simp only [ciSup_pos hh]
              -- Bound using Cauchy-Schwarz (same as in Z_le_sigma_mul_localComplexity)
              have h_cs : |∑ i, w i * h (x i)| ≤ Real.sqrt (∑ i, (w i)^2) * Real.sqrt (∑ i, (h (x i))^2) := by
                rw [abs_le]
                constructor
                · have h' := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => -w i) (fun i => h (x i))
                  simp_rw [neg_mul, Finset.sum_neg_distrib, neg_sq] at h'
                  linarith
                · exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ w (fun i => h (x i))
              have h_norm_eq : Real.sqrt (∑ i, (h (x i))^2) = Real.sqrt n * u := by
                have hh_norm := hh.2
                rw [empiricalNorm] at hh_norm
                have h_sum : ∑ i, (h (x i))^2 = n * u^2 := by
                  have h_inner_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i, (h (x i))^2 := by positivity
                  have h_eq : (n : ℝ)⁻¹ * ∑ i, (h (x i))^2 = u^2 := by
                    calc (n : ℝ)⁻¹ * ∑ i, (h (x i))^2
                        = Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (h (x i))^2) ^ 2 := (sq_sqrt h_inner_nonneg).symm
                      _ = u ^ 2 := by rw [hh_norm]
                  have hn_pos' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
                  field_simp at h_eq ⊢
                  linarith
                rw [h_sum, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_of_lt hu)]
              calc |σ / n * ∑ i, w i * h (x i)| = |σ| / n * |∑ i, w i * h (x i)| := by
                    have h_abs_quot : |σ / ↑n| = |σ| / ↑n := by
                      rw [abs_div]
                      congr 1
                      exact abs_of_pos (Nat.cast_pos.mpr hn)
                    rw [abs_mul, h_abs_quot]
                _ ≤ |σ| / n * (Real.sqrt (∑ i, (w i)^2) * Real.sqrt (∑ i, (h (x i))^2)) := by
                    apply mul_le_mul_of_nonneg_left h_cs; positivity
                _ = |σ| / n * (Real.sqrt (∑ i, (w i)^2) * (Real.sqrt n * u)) := by rw [h_norm_eq]
                _ = |σ| * u * Real.sqrt (∑ i, (w i)^2) / Real.sqrt n := by
                    field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring
                _ ≤ |σ| * u * Real.sqrt (∑ i, (w i)^2) / Real.sqrt n + 1 := le_add_of_nonneg_right (by linarith)
            · -- h ∉ sphere, so inner iSup = sSup ∅ = 0
              have h_eq_zero : (⨆ _ : h ∈ empiricalSphere n H u x, |σ / n * ∑ i, w i * h (x i)|) = 0 := by
                have h_range_empty : Set.range (fun _ : h ∈ empiricalSphere n H u x => |σ / n * ∑ i, w i * h (x i)|) = ∅ := by
                  ext y; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false]
                  intro ⟨hmem, _⟩; exact hh hmem
                simp only [iSup, h_range_empty, Real.sSup_empty]
              rw [h_eq_zero]; positivity
          · -- Member of range
            simp only [Set.mem_range]
            exact ⟨g', ciSup_pos hg'_sphere⟩

  -- Now apply Gaussian Lipschitz concentration

  -- Define lifted function on EuclideanSpace
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let μ_E := stdGaussianE n
  let Z_E : EuclideanSpace ℝ (Fin n) → ℝ := Z_supremum n σ H u x ∘ e

  -- Derive hZ_E_lip from Z_supremum_lipschitz using hne and sphere boundedness
  -- Z_supremum_lipschitz directly gives Lipschitz for Z_E = Z_supremum ∘ e on EuclideanSpace
  have hbdd_sphere := sphere_bddAbove_with_sigma hσ hbdd
  have hZ_E_lip : LipschitzWith (Real.toNNReal (σ * u / Real.sqrt n)) Z_E :=
    Z_supremum_lipschitz hn σ u hσ hu H x hne hbdd_sphere

  -- Convert Lipschitz constant to ℝ≥0 for the concentration lemma
  have hL_pos : (0 : NNReal) < (σ * u / Real.sqrt n).toNNReal := by
    exact Real.toNNReal_pos.mpr hL

  -- Apply general Lipschitz concentration on EuclideanSpace
  have h_conc_E := GaussianLipConcen.gaussian_lipschitz_concentration_one_sided
      hn hL_pos hZ_E_lip (u^2) (sq_pos_of_pos hu)

  -- Transfer: integrals match by change of variables
  have h_int_eq : ∫ y, Z_E y ∂μ_E = ∫ w, Z_supremum n σ H u x w ∂(stdGaussianPi n) := by
    rw [integral_stdGaussianE_eq]
    congr 1

  -- Transfer: measures of sets match
  have h_meas_eq : μ_E {y | u^2 ≤ Z_E y - ∫ z, Z_E z ∂μ_E} =
      stdGaussianPi n {w | u^2 ≤ Z_supremum n σ H u x w - ∫ z, Z_supremum n σ H u x z ∂(stdGaussianPi n)} := by
    -- First rewrite the integral using h_int_eq
    conv_lhs => rw [h_int_eq]
    simp only [μ_E, stdGaussianE]
    rw [Measure.map_apply]
    · congr 1
    · exact e.symm.continuous.measurable
    · apply measurableSet_le measurable_const
      apply Measurable.sub
      -- Z_E = Z_supremum ∘ e is measurable (from Lipschitz)
      · exact hZ_E_lip.continuous.measurable
      · exact measurable_const

  -- The concentration bound transfers
  have h_conc : (stdGaussianPi n {w | u^2 ≤ Z_supremum n σ H u x w -
      ∫ z, Z_supremum n σ H u x z ∂(stdGaussianPi n)}).toReal ≤
      exp (-(u^2)^2 / (2 * (σ * u / Real.sqrt n)^2)) := by
    rw [← h_meas_eq]
    convert h_conc_E using 2
    simp only [Real.coe_toNNReal _ (le_of_lt hL)]

  -- The exponent simplifies: -u⁴/(2(σu/√n)²) = -u⁴/(2σ²u²/n) = -nu²/(2σ²)
  have h_exp_eq : -(u^2)^2 / (2 * (σ * u / Real.sqrt n)^2) = -n * u^2 / (2 * σ^2) := by
    have hsqrt_ne : Real.sqrt n ≠ 0 := Real.sqrt_ne_zero'.mpr hn_pos
    have hsqrt_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt (le_of_lt hn_pos)
    field_simp
    rw [hsqrt_sq]

  -- Monotonicity of measure
  calc (stdGaussianPi n (badEvent n σ H u x)).toReal
      ≤ (stdGaussianPi n {w | 2 * u^2 ≤ Z_supremum n σ H u x w}).toReal := by
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        exact measure_mono h_subset
    _ ≤ (stdGaussianPi n {w | u^2 ≤ Z_supremum n σ H u x w -
        ∫ y, Z_supremum n σ H u x y ∂(stdGaussianPi n)}).toReal := by
        -- Use expectation bound: E[Z(u)] ≤ uδ* ≤ u² (since δ* ≤ u)
        apply ENNReal.toReal_mono (measure_ne_top _ _)
        apply measure_mono
        intro w hw
        simp only [Set.mem_setOf_eq] at hw ⊢
        have h_exp := Z_expectation_bound hn hσ hδ hu hδu H hH x hCI hint_u hint_δ hbdd
        have h_exp' : ∫ y, Z_supremum n σ H u x y ∂(stdGaussianPi n) ≤ u * δ_star := h_exp
        have h_exp'' : u * δ_star ≤ u^2 := by nlinarith
        linarith
    _ ≤ exp (-(u^2)^2 / (2 * (σ * u / Real.sqrt n)^2)) := h_conc
    _ = exp (-n * u^2 / (2 * σ^2)) := by rw [h_exp_eq]
end LeastSquares
