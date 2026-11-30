-- Prove2me | solution 1 for GaussianLipConcen.lipschitz_exp_centered_integrable_E
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:53:41.187988+00:00
-- url     : https://prove2.me/submissions/21cceadb-6fa9-43e1-887e-1b7da0938a49

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_6a.hex_86.Thm_GaussianLipConcen_lipschitz_exp_integrable
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous
import Theorems.hex_4e.hex_8b.Thm_GaussianMeasure_integral_stdGaussianE_eq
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
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ) :
    let μ := stdGaussianE n
    Integrable (fun x => exp (t * (f x - ∫ y, f y ∂μ))) μ := by
  let μ := stdGaussianE n
  let e := EuclideanSpace.equiv (Fin n) ℝ
  let f' := f ∘ e.symm
  let μ' := stdGaussianPi n
  have hf'_lip : LipschitzWith (Real.toNNReal (Real.sqrt n * (L : ℝ))) f' := by
    have he_lip : LipschitzWith (Real.toNNReal (Real.sqrt n)) e.symm := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro w₁ w₂
      rw [Real.coe_toNNReal _ (Real.sqrt_nonneg n)]
      have h_norm : ∀ v : Fin n → ℝ, ‖e.symm v‖ ≤ Real.sqrt n * ‖v‖ := by
        intro v
        rw [EuclideanSpace.norm_eq]
        have h_sum : ∑ i, ‖v i‖^2 ≤ n * ‖v‖^2 := by
          have h_each : ∀ i, ‖v i‖^2 ≤ ‖v‖^2 := fun i => by
            have := norm_le_pi_norm v i
            exact sq_le_sq' (by linarith [norm_nonneg (v i)]) this
          calc ∑ i, ‖v i‖^2 ≤ ∑ _ : Fin n, ‖v‖^2 := Finset.sum_le_sum (fun i _ => h_each i)
            _ = n * ‖v‖^2 := by simp
        calc Real.sqrt (∑ i, ‖v i‖^2)
            ≤ Real.sqrt (n * ‖v‖^2) := Real.sqrt_le_sqrt h_sum
          _ = Real.sqrt n * Real.sqrt (‖v‖^2) := Real.sqrt_mul (Nat.cast_nonneg n) _
          _ = Real.sqrt n * |‖v‖| := by rw [Real.sqrt_sq_eq_abs]
          _ = Real.sqrt n * ‖v‖ := by rw [abs_of_nonneg (norm_nonneg _)]
      calc dist (e.symm w₁) (e.symm w₂) = ‖e.symm w₁ - e.symm w₂‖ := dist_eq_norm _ _
        _ = ‖e.symm (w₁ - w₂)‖ := by simp [map_sub]
        _ ≤ Real.sqrt n * ‖w₁ - w₂‖ := h_norm _
        _ = Real.sqrt n * dist w₁ w₂ := by rw [dist_eq_norm]
    have hf_lip' : LipschitzWith (Real.toNNReal (L : ℝ)) f := by
      simp only [Real.toNNReal_coe]; exact hf
    have h := hf_lip'.comp he_lip
    simp only [mul_comm (Real.sqrt n) (L : ℝ)] at h ⊢
    convert h using 2
    rw [Real.toNNReal_mul (NNReal.coe_nonneg L), Real.toNNReal_coe]
  have h_int' := lipschitz_exp_integrable (by positivity : 0 ≤ Real.sqrt n * (L : ℝ)) hf'_lip t
  have h_mean : ∫ y, f y ∂μ = ∫ w, f' w ∂μ' := by
    rw [integral_stdGaussianE_eq]; rfl
  unfold stdGaussianE
  have h_aesm : AEStronglyMeasurable
      (fun x => exp (t * (f x - ∫ y, f y ∂Measure.map e.symm μ'))) (Measure.map e.symm μ') := by
    apply Continuous.aestronglyMeasurable
    apply continuous_exp.comp
    apply Continuous.mul continuous_const
    apply Continuous.sub hf.continuous continuous_const
  have h_aem : AEMeasurable e.symm μ' := e.symm.continuous.measurable.aemeasurable
  rw [integrable_map_measure h_aesm h_aem]
  convert h_int' using 1
  ext w
  simp only [Function.comp_apply, f']
  simp only [μ, μ', f', stdGaussianE, e] at h_mean ⊢
  rw [h_mean]
  rfl
end GaussianLipConcen
