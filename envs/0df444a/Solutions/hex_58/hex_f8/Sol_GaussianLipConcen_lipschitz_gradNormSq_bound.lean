-- Prove2me | solution 1 for GaussianLipConcen.lipschitz_gradNormSq_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:25:51.754505+00:00
-- url     : https://prove2.me/submissions/886bb4f7-0af6-4741-b5b9-8d12d540c33f

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_a7.hex_bd.Thm_LogSobolev_logExtendedReal_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] BernoulliLSI.jensenGap_self
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.logExtendedReal_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Finset BigOperators Function GaussianMeasure GaussianSobolev
open scoped ENNReal
open GaussianLipConcen
variable {n : ℕ}
namespace GaussianLipConcen
theorem _root_.solution {f : (Fin n → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : LipschitzWith (Real.toNNReal L) f)
    (hf_C1 : ContDiff ℝ 1 f) (x : Fin n → ℝ) :
    GaussianLSI.gradNormSq n f x ≤ L^2 := by
  unfold GaussianLSI.gradNormSq
  let E := EuclideanSpace ℝ (Fin n)
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let f' : E → ℝ := f ∘ e
  have hf'_lip : LipschitzWith (Real.toNNReal L) f' := by
    have he_lip : LipschitzWith 1 e := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [NNReal.coe_one, one_mul]
      have key : ∀ z : E, ‖e z‖ ≤ ‖z‖ := fun z => by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
        intro i
        rw [EuclideanSpace.norm_eq]
        -- ‖(e z) i‖ = |z i| ≤ sqrt(∑ⱼ |z j|²)
        have h_eq : (e z) i = z i := rfl
        rw [h_eq, Real.norm_eq_abs]
        have h_sq : |z i|^2 ≤ ∑ j, |z j|^2 := Finset.single_le_sum
          (f := fun j => |z j|^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        calc |z i| = Real.sqrt (|z i|^2) := by rw [Real.sqrt_sq (abs_nonneg _)]
          _ ≤ Real.sqrt (∑ j, |z j|^2) := Real.sqrt_le_sqrt h_sq
      calc dist (e x) (e y) = ‖e x - e y‖ := dist_eq_norm _ _
        _ = ‖e (x - y)‖ := by simp [map_sub]
        _ ≤ ‖x - y‖ := key (x - y)
        _ = dist x y := (dist_eq_norm _ _).symm
    have h := hf_lip.comp he_lip
    simp only [mul_one] at h
    exact h
  -- The partial derivatives of f equal those of f' at corresponding points
  have h_partial_eq : ∀ i, GaussianLSI.partialDeriv i f x = fderiv ℝ f' (e.symm x) (EuclideanSpace.single i 1) := by
    intro i
    simp only [GaussianLSI.partialDeriv, f']
    -- The derivative of f ∘ e at e.symm x applied to EuclideanSpace.single i 1
    -- equals the derivative of f at x applied to Pi.single i 1
    have h_chain := fderiv_comp (e.symm x) (hf_C1.differentiable (by norm_num) (e (e.symm x))) e.differentiable.differentiableAt
    rw [h_chain]
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    -- fderiv of ContinuousLinearEquiv is itself
    rw [ContinuousLinearEquiv.fderiv]
    simp only [ContinuousLinearEquiv.coe_coe]
    -- e (EuclideanSpace.single i 1) = Pi.single i 1
    rfl
  -- For EuclideanSpace, use the orthonormal basis to get ∑ᵢ (L eᵢ)² = ‖L‖²
  -- Combined with ‖fderiv f'‖ ≤ L (from Lipschitz), we get the bound
  have h_fderiv_bound : ‖fderiv ℝ f' (e.symm x)‖ ≤ L := by
    have := norm_fderiv_le_of_lipschitz ℝ hf'_lip (x₀ := e.symm x)
    simp only [Real.coe_toNNReal L hL] at this
    exact this
  -- On EuclideanSpace, the basis is orthonormal, so ∑ᵢ |L(eᵢ)|² = ‖L‖²
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have h_sum_sq : ∑ i, (fderiv ℝ f' (e.symm x) (b i))^2 = ‖fderiv ℝ f' (e.symm x)‖^2 := by
    -- Use Riesz representation: L = ⟨a, ·⟩ where a = toDual.symm L
    -- Then L(b i) = ⟨a, b i⟩ and ∑ᵢ |L(b i)|² = ‖a‖² = ‖L‖²
    haveI : CompleteSpace E := inferInstance
    let L := fderiv ℝ f' (e.symm x)
    -- L is continuous, so it has a Riesz representative
    let a : E := (InnerProductSpace.toDual ℝ E).symm L
    have ha : ∀ v, L v = @inner ℝ E _ a v := fun v => by
      exact InnerProductSpace.toDual_symm_apply.symm
    -- ∑ᵢ |⟨a, b i⟩|² = ‖a‖² by Parseval/orthonormal basis
    have h_parseval := b.sum_sq_norm_inner_right a
    -- For real inner products: ‖inner x y‖ = |inner x y|, and inner is symmetric
    have h_parseval' : ∑ i, (@inner ℝ E _ a (b i))^2 = ‖a‖^2 := by
      convert h_parseval using 2 with i
      rw [real_inner_comm]
      rw [Real.norm_eq_abs, ← sq_abs]
    -- ‖a‖ = ‖L‖ by Riesz isometry
    have h_norm : ‖a‖ = ‖L‖ := by
      simp only [a]
      rw [LinearIsometryEquiv.norm_map]
    calc ∑ i, (L (b i))^2 = ∑ i, (@inner ℝ E _ a (b i))^2 := by simp [ha]
      _ = ‖a‖^2 := h_parseval'
      _ = ‖L‖^2 := by rw [h_norm]
  -- Now combine: the partial derivatives equal L(b i), so their sum of squares equals ‖L‖² ≤ L²
  have h_basis_eq : ∀ i, b i = EuclideanSpace.single i 1 := fun i =>
    EuclideanSpace.basisFun_apply (Fin n) ℝ i
  calc ∑ i : Fin n, (GaussianLSI.partialDeriv i f x)^2
      = ∑ i, (fderiv ℝ f' (e.symm x) (EuclideanSpace.single i 1))^2 := by simp [h_partial_eq]
    _ = ∑ i, (fderiv ℝ f' (e.symm x) (b i))^2 := by simp [h_basis_eq]
    _ = ‖fderiv ℝ f' (e.symm x)‖^2 := h_sum_sq
    _ ≤ L^2 := sq_le_sq' (by linarith [norm_nonneg (fderiv ℝ f' (e.symm x))]) h_fderiv_bound
end GaussianLipConcen
