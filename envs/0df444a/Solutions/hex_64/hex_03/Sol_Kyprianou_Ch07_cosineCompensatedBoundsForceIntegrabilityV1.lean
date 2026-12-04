-- Prove2me | solution 1 for Kyprianou.Ch07.cosineCompensatedBoundsForceIntegrabilityV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:17:21.492158+00:00
-- url     : https://prove2.me/submissions/d437bbdb-e742-4b9f-9e4d-5145db0239f2

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open Filter MeasureTheory Set
open scoped Topology ENNReal
set_option autoImplicit false

theorem solution
    (R : ℝ → ℝ) (hR : Measurable R) (hpos : ∀ θ, 0 ≤ R θ)
    (δ : ℝ) (hδ : δ ≤ Real.pi) (C : ℝ)
    (hI : ∀ j : ℕ, IntegrableOn (fun θ => (1-Real.cos (θ*(j:ℝ)))*R θ) (Ioo (-δ) δ) volume)
    (hC : ∀ j : ℕ, (∫ θ in Ioo (-δ) δ, (1-Real.cos (θ*(j:ℝ)))*R θ) ≤ C) :
    IntegrableOn R (Ioo (-δ) δ) volume := by
  have complexGeometricCesaroVanishesV1 (z : ℂ) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, z^j)/(n:ℂ)) atTop (𝓝 0) := by
    have hnorm (n : ℕ) :
        ‖(∑ j ∈ Finset.range n, z^j)/(n:ℂ)‖ ≤ (2/‖z-1‖) * ((n:ℝ)⁻¹) := by
      have he := geom_sum_eq hne n
      rw [he,norm_div,norm_div,Complex.norm_natCast,← div_eq_mul_inv]
      have hzd : ‖z^n-1‖ ≤ 2 := by
        calc
          _ ≤ ‖z^n‖+‖(1:ℂ)‖ := norm_sub_le _ _
          _ ≤ 2 := by rw [norm_pow,norm_one]; linarith [pow_le_one₀ (norm_nonneg z) hz (n := n)]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hzd (norm_nonneg _)) (Nat.cast_nonneg _)
    have hlim : Tendsto (fun n : ℕ => (2/‖z-1‖) * ((n:ℝ)⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_def] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (2/‖z-1‖)
    exact squeeze_zero_norm hnorm hlim
  have cosineCesaroVanishesOnPuncturedWindowV1 (θ : ℝ) (hθ : |θ| < Real.pi)
      (hne : θ ≠ 0) :
      Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, Real.cos (θ*(j:ℝ)))/(n:ℝ))
        atTop (𝓝 0) := by
    let z := Complex.exp ((θ:ℂ)*Complex.I)
    have hz : ‖z‖ = 1 := by simp [z,Complex.norm_exp]
    have hne' : z ≠ 1 := by
      intro he
      have h := congrArg Complex.re he
      have hcos : Real.cos θ = 1 := by simpa [z,Complex.exp_re] using h
      have hb := Real.cos_le_one_sub_mul_cos_sq hθ.le
      have hp : 0 < 2 / Real.pi^2 * θ^2 := mul_pos (by positivity) (sq_pos_of_ne_zero hne)
      linarith
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (complexGeometricCesaroVanishesV1 z hz.le hne')
    have he (n : ℕ) :
        (((∑ j ∈ Finset.range n, z^j)/(n:ℂ)).re) =
        (∑ j ∈ Finset.range n, Real.cos (θ*(j:ℝ)))/(n:ℝ) := by
      rw [show (n:ℂ) = ((n:ℝ):ℂ) by norm_cast,div_eq_mul_inv, ← Complex.ofReal_inv]
      simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.re_sum,
        ← div_eq_mul_inv]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [show z^j = Complex.exp (((θ*(j:ℝ):ℝ):ℂ)*Complex.I) by
        dsimp only [z]; rw [← Complex.exp_nat_mul]; push_cast; ring]
      simp [Complex.exp_re]
    simpa only [Function.comp_def,he,Complex.zero_re] using h
  let μ := (volume : Measure ℝ).restrict (Ioo (-δ) δ)
  let f (j : ℕ) (θ : ℝ) := (1-Real.cos (θ*(j:ℝ)))*R θ
  let F (n : ℕ) (θ : ℝ) := (↑(n+1):ℝ)⁻¹ * ∑ j ∈ Finset.range (n+1), f j θ
  have hf (j : ℕ) : Measurable (f j) :=
    (measurable_const.sub (Real.continuous_cos.measurable.comp (measurable_id.mul_const _))).mul hR
  have hF (n : ℕ) : Measurable (F n) := by
    dsimp only [F]
    exact (Finset.measurable_sum _ fun j _ => hf j).const_mul _
  have hF0 (n : ℕ) (θ : ℝ) : 0 ≤ F n θ := by
    apply mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    exact Finset.sum_nonneg fun j _ => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hpos _)
  have hFI (n : ℕ) : Integrable (F n) μ := by
    dsimp only [F]
    exact (integrable_finset_sum _ fun j _ => hI j).const_mul _
  have hFC (n : ℕ) : (∫ θ, F n θ ∂μ) ≤ C := by
    dsimp only [F]
    rw [integral_const_mul,integral_finset_sum _ (fun j _ => hI j)]
    calc
      _ ≤ (↑(n+1):ℝ)⁻¹ * ∑ _j ∈ Finset.range (n+1), C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hC j) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = C := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        have hne : (↑(n+1):ℝ) ≠ 0 := by positivity
        exact inv_mul_cancel_left₀ hne C
  have hFconv : ∀ᵐ θ ∂μ, Tendsto (fun n => F n θ) atTop (𝓝 (R θ)) := by
    have ha : ∀ᵐ θ ∂μ, θ ∈ Ioo (-δ) δ := ae_restrict_mem measurableSet_Ioo
    have hz : ∀ᵐ θ ∂μ, θ ≠ 0 := ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [ha,hz] with θ hθ hθ0
    have ht := (cosineCesaroVanishesOnPuncturedWindowV1 θ ((abs_lt.mpr hθ).trans_le hδ) hθ0).comp
      (tendsto_add_atTop_nat 1)
    have he (n : ℕ) :
        F n θ = (1-(∑ j ∈ Finset.range (n+1), Real.cos (θ*(j:ℝ)))/(↑(n+1):ℝ))*R θ := by
      dsimp only [F,f]
      rw [← Finset.sum_mul,Finset.sum_sub_distrib]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
      field_simp
    simp only [he]
    simpa only [sub_zero,one_mul,Function.comp_def] using ((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul_const (R θ)
  refine ⟨hR.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall hpos)).mpr ?_⟩
  have hMass (n : ℕ) : (∫⁻ θ, ENNReal.ofReal (F n θ) ∂μ) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFI n) (Eventually.of_forall (hF0 n))]
    exact ENNReal.ofReal_le_ofReal (hFC n)
  calc
    _ = ∫⁻ θ, liminf (fun n => ENNReal.ofReal (F n θ)) atTop ∂μ := lintegral_congr_ae
      (hFconv.mono fun _ h => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ θ, ENNReal.ofReal (F n θ) ∂μ) atTop :=
      lintegral_liminf_le (fun n => ENNReal.measurable_ofReal.comp (hF n))
    _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal C) atTop := liminf_le_liminf (Eventually.of_forall hMass)
    _ = ENNReal.ofReal C := by simp
    _ < ⊤ := ENNReal.ofReal_lt_top

