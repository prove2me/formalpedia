-- Prove2me | solution 1 for LeastSquares.linear_bddAbove_at_radius
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:20:52.551081+00:00
-- url     : https://prove2.me/submissions/3b0adfb8-fd60-451b-9438-9a951a6d3088

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_76.hex_02.Thm_LeastSquares_shiftedClass_eq_self_of_linear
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
attribute [local simp] LeastSquares.empiricalToEuclidean_euclideanToEmpirical
attribute [local simp] LeastSquares.euclideanToEmpirical_empiricalToEuclidean
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory GaussianMeasure
open LeastSquares
variable {n d : ℕ}
namespace LeastSquares
theorem _root_.solution (hn : 0 < n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : 0 < u)
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    ∀ w : Fin n → ℝ, BddAbove {y | ∃ h ∈ localizedBall (shiftedClass (linearPredictorClass d) f_star) u x,
      y = |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|} := by
  rw [shiftedClass_eq_self_of_linear hf_star]
  intro w
  -- Bound: |n⁻¹ ∑ w_i h(x_i)| ≤ n⁻¹ · ‖w‖₂ · ‖(h(x_i))‖₂ ≤ n⁻¹ · ‖w‖₂ · √n · u
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Interpret w as EuclideanSpace for Cauchy-Schwarz
  let w' : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm w
  use (n : ℝ)⁻¹ * Real.sqrt n * ‖w'‖ * u
  intro y hy
  obtain ⟨h, ⟨_, hh_norm⟩, rfl⟩ := hy
  -- Interpret h(x_i) as EuclideanSpace for Cauchy-Schwarz
  let hx : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => h (x i))
  -- |n⁻¹ * ∑ w_i h(x_i)| ≤ n⁻¹ * √n * ‖w‖ * u
  have h_sum_eq : ∑ i, w i * h (x i) = @inner ℝ _ _ w' hx := by
    have h_inner_eq : @inner ℝ _ _ w' hx = ∑ i, h (x i) * w i := by
      simp [w', hx, PiLp.inner_apply]
    calc
      ∑ i, w i * h (x i) = ∑ i, h (x i) * w i := by
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
      _ = @inner ℝ _ _ w' hx := h_inner_eq.symm
  have h_sum_bound : |∑ i, w i * h (x i)| ≤ Real.sqrt n * ‖w'‖ * u := by
    rw [h_sum_eq]
    calc |@inner ℝ _ _ w' hx|
        ≤ ‖w'‖ * ‖hx‖ := abs_real_inner_le_norm w' hx
      _ ≤ ‖w'‖ * (Real.sqrt n * u) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg w')
          -- ‖hx‖ ≤ √n · u from empiricalNorm h ≤ u
          have h_emp : empiricalNorm n (fun i => h (x i)) ≤ u := hh_norm
          unfold empiricalNorm at h_emp
          have h_hx_norm : ‖hx‖ = Real.sqrt (∑ i, (h (x i))^2) := by
            simp only [hx, EuclideanSpace.norm_eq]
            congr 1
            simp only [WithLp.equiv_symm_apply_ofLp]
            simp_rw [Real.norm_eq_abs, sq_abs]
          rw [h_hx_norm]
          have h_sqrt : Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (h (x i))^2) ≤ u := h_emp
          have h_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i, (h (x i))^2 := by positivity
          have h_sqrt_nonneg : 0 ≤ Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (h (x i))^2) := Real.sqrt_nonneg _
          have h_neg_u : -u ≤ Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (h (x i))^2) := by linarith
          have h_ineq : (n : ℝ)⁻¹ * ∑ i, (h (x i))^2 ≤ u^2 := by
            calc (n : ℝ)⁻¹ * ∑ i, (h (x i))^2
                = (Real.sqrt ((n : ℝ)⁻¹ * ∑ i, (h (x i))^2))^2 := by
                  rw [Real.sq_sqrt h_nonneg]
              _ ≤ u^2 := sq_le_sq' h_neg_u h_sqrt
          have h_sum : ∑ i, (h (x i))^2 ≤ n * u^2 := by
            have hmul := mul_le_mul_of_nonneg_left h_ineq (le_of_lt hn_pos)
            have h_cancel : (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i, (h (x i))^2) = ∑ i, (h (x i))^2 := by
              field_simp
            rwa [h_cancel] at hmul
          calc Real.sqrt (∑ i, (h (x i))^2)
              ≤ Real.sqrt (n * u^2) := Real.sqrt_le_sqrt h_sum
            _ = Real.sqrt n * u := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (le_of_lt hu)]
      _ = Real.sqrt n * ‖w'‖ * u := by ring
  calc |(n : ℝ)⁻¹ * ∑ i, w i * h (x i)|
      = (n : ℝ)⁻¹ * |∑ i, w i * h (x i)| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    _ ≤ (n : ℝ)⁻¹ * (Real.sqrt n * ‖w'‖ * u) := by
        apply mul_le_mul_of_nonneg_left h_sum_bound (le_of_lt (inv_pos.mpr hn_pos))
    _ = (n : ℝ)⁻¹ * Real.sqrt n * ‖w'‖ * u := by ring
end LeastSquares
