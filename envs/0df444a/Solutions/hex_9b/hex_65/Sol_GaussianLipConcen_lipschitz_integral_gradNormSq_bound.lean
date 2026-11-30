-- Prove2me | solution 1 for GaussianLipConcen.lipschitz_integral_gradNormSq_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:18:03.098885+00:00
-- url     : https://prove2.me/submissions/ec361060-85a0-4ffe-983b-68b697064943

import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
import Definitions.hex_f8.hex_30.Def_SLT_LipschitzProperty
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Definitions.hex_49.hex_3f.Def_SLT_GaussianSobolevDense_LipschitzMollification
import Definitions.hex_88.hex_db.Def_SLT_GaussianLipConcen
import Theorems.hex_58.hex_f8.Thm_GaussianLipConcen_lipschitz_gradNormSq_bound
import Theorems.hex_47.hex_cd.Thm_GaussianLipConcen_lipschitz_gradNormSq_integrable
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
    (hf_C1 : ContDiff ℝ 1 f) :
    ∫ x, GaussianLSI.gradNormSq n f x ∂(stdGaussianPi n) ≤ L^2 := by
  haveI : IsProbabilityMeasure (stdGaussianPi n) :=
    stdGaussianPi_isProbabilityMeasure
  calc ∫ x, GaussianLSI.gradNormSq n f x ∂(stdGaussianPi n)
      ≤ ∫ _, L^2 ∂(stdGaussianPi n) := by
        apply integral_mono (lipschitz_gradNormSq_integrable hL hf_lip hf_C1) (integrable_const _)
        intro x
        exact lipschitz_gradNormSq_bound hL hf_lip hf_C1 x
    _ = L^2 := by simp
end GaussianLipConcen
