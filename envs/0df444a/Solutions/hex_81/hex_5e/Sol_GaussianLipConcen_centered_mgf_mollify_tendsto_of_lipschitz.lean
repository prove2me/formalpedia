-- Prove2me | solution 1 for GaussianLipConcen.centered_mgf_mollify_tendsto_of_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:59:12.474021+00:00
-- url     : https://prove2.me/submissions/5f461d16-621e-4c66-aceb-cb0bbc35218f

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_88.hex_7b.Thm_GaussianLipConcen_integral_mollify_tendsto_of_lipschitz
import Theorems.hex_54.hex_a1.Thm_GaussianLipConcen_mgf_mollify_tendsto_of_lipschitz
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
open Filter Topology
open scoped NNReal Topology
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
namespace GaussianLipConcen
theorem _root_.solution {f : 𝔼 → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (t : ℝ) :
    Tendsto (fun ε => ∫ x, exp (t * (mollify ε f x - ∫ y, mollify ε f y ∂(stdGaussianE n)))
        ∂(stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, exp (t * (f x - ∫ y, f y ∂(stdGaussianE n)))
        ∂(stdGaussianE n))) := by
  let μ := stdGaussianE n
  have h_factor : ∀ (g : 𝔼 → ℝ) (x : 𝔼),
      exp (t * (g x - ∫ y, g y ∂μ)) = exp (-t * ∫ y, g y ∂μ) * exp (t * g x) := by
    intro g x
    have h_eq : t * (g x - ∫ y, g y ∂μ) = -t * ∫ y, g y ∂μ + t * g x := by ring
    rw [h_eq, exp_add]
  have h_factor' : ∀ (g : 𝔼 → ℝ),
      (∫ x, exp (t * (g x - ∫ y, g y ∂μ)) ∂μ) =
        exp (-t * ∫ y, g y ∂μ) * (∫ x, exp (t * g x) ∂μ) := by
    intro g
    simp_rw [h_factor]
    exact MeasureTheory.integral_const_mul _ _
  have h_goal : Tendsto (fun ε => exp (-t * ∫ y, mollify ε f y ∂μ) * (∫ x, exp (t * mollify ε f x) ∂μ))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (exp (-t * ∫ y, f y ∂μ) * (∫ x, exp (t * f x) ∂μ))) := by
    apply Tendsto.mul
    · have h_int_conv := integral_mollify_tendsto_of_lipschitz (n := n) hf
      have h_scaled : Tendsto (fun ε => -t * ∫ y, mollify ε f y ∂μ)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-t * ∫ y, f y ∂μ)) := Tendsto.const_mul _ h_int_conv
      exact (continuous_exp.tendsto _).comp h_scaled
    · exact mgf_mollify_tendsto_of_lipschitz hf t
  simp only [μ] at h_factor' h_goal ⊢
  convert h_goal using 1
  · ext ε
    exact h_factor' (mollify ε f)
  · rw [h_factor' f]
end GaussianLipConcen
