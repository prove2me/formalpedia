-- Prove2me | solution 1 for LeastSquares.linear_empiricalSphere_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:21:48.122296+00:00
-- url     : https://prove2.me/submissions/4a6b3fea-e892-45d3-9c27-7cbcd3864e25

import Definitions.hex_8f.hex_60.Def_SLT_LeastSquares_MasterErrorBound
import Definitions.hex_fa.hex_44.Def_SLT_LeastSquares_LinearRegression_GaussianComplexity
import Definitions.hex_6a.hex_79.Def_SLT_LeastSquares_DudleyApplication
import Definitions.hex_ee.hex_2e.Def_SLT_LeastSquares_LinearRegression_MinimaxRate
import Theorems.hex_46.hex_34.Thm_LeastSquares_empiricalNorm_smul_linear
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
import Theorems.hex_9b.hex_03.Thm_LeastSquares_empiricalNorm_linear
import Theorems.hex_c0.hex_9d.Thm_LeastSquares_empiricalToEuclidean_euclideanToEmpirical
import Theorems.hex_13.hex_b9.Thm_LeastSquares_euclideanToEmpirical_empiricalToEuclidean
import Theorems.hex_76.hex_02.Thm_LeastSquares_shiftedClass_eq_self_of_linear
import Theorems.hex_0d.hex_dd.Thm_LeastSquares_smul_mem_linearPredictorClass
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
theorem _root_.solution (hn : 0 < n) (hd : 0 < d)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {u : ℝ} (hu : 0 < u)
    (hinj : Function.Injective (designMatrixMul x))
    {f_star : EuclideanSpace ℝ (Fin d) → ℝ} (hf_star : f_star ∈ linearPredictorClass d) :
    (empiricalSphere n (shiftedClass (linearPredictorClass d) f_star) u x).Nonempty := by
  rw [shiftedClass_eq_self_of_linear hf_star]
  -- We need to find θ such that empiricalNorm(⟨θ,·⟩) = u
  -- Strategy: Find any θ₀ with nonzero empirical norm, then scale
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  -- Get a nonzero vector: the first standard basis vector
  let j₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    rw [PiLp.single_eq_zero_iff] at h
    exact one_ne_zero h
  -- Since hinj is injective, designMatrixMul x e₀ ≠ 0
  have hXe₀_ne : designMatrixMul x e₀ ≠ 0 := by
    intro h
    apply he₀_ne
    have h0 : designMatrixMul x 0 = 0 := by
      have : (0 : EuclideanSpace ℝ (Fin d)) = (0 : ℝ) • e₀ := by simp
      rw [this, designMatrixMul_smul, zero_smul]
    exact hinj (h.trans h0.symm)
  -- Thus ‖designMatrixMul x e₀‖ > 0
  have hXe₀_norm_pos : 0 < ‖designMatrixMul x e₀‖ := norm_pos_iff.mpr hXe₀_ne
  -- The linear function has positive empirical norm
  have h_emp_norm_pos : 0 < empiricalNorm n (fun i => @inner ℝ _ _ e₀ (x i)) := by
    rw [empiricalNorm_linear x e₀]
    apply mul_pos
    · exact Real.sqrt_pos.mpr (inv_pos.mpr hn_pos)
    · exact hXe₀_norm_pos
  -- Scale to get exact norm u
  let r := empiricalNorm n (fun i => @inner ℝ _ _ e₀ (x i))
  let c := u / r
  have hc_pos : 0 < c := div_pos hu h_emp_norm_pos
  let θ := c • e₀
  -- The function f(z) = ⟨θ, z⟩ is in linearPredictorClass
  use fun z => @inner ℝ _ _ θ z
  constructor
  · -- f ∈ linearPredictorClass d
    have he₀_mem : (fun z => @inner ℝ _ _ e₀ z) ∈ linearPredictorClass d := ⟨e₀, rfl⟩
    have h_smul : (fun z => @inner ℝ _ _ θ z) = c • (fun z => @inner ℝ _ _ e₀ z) := by
      ext z
      simp only [θ, Pi.smul_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    rw [h_smul]
    exact smul_mem_linearPredictorClass he₀_mem
  · -- empiricalNorm = u
    show empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) = u
    have h_inner_smul : ∀ z, @inner ℝ _ _ θ z = c * @inner ℝ _ _ e₀ z := by
      intro z
      simp only [θ, inner_smul_left, RCLike.conj_to_real]
    simp_rw [h_inner_smul]
    rw [empiricalNorm_smul_linear x e₀ (le_of_lt hc_pos)]
    simp only [c, r]
    rw [div_mul_cancel₀]
    exact ne_of_gt h_emp_norm_pos
end LeastSquares
