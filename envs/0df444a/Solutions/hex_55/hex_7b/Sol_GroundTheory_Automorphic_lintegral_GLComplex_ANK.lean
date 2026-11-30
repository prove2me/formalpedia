-- Prove2me | solution 1 for GroundTheory.Automorphic.lintegral_GLComplex_ANK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:21:19.262259+00:00
-- url     : https://prove2.me/submissions/8e6f6a1e-c462-429f-bff3-b71f20d48d13

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_c8.hex_72.Thm_GroundTheory_Automorphic_isInvInvariant_of_isMulRightInvariant
import Theorems.hex_5e.hex_89.Thm_GroundTheory_Automorphic_isMulRightInvariant_of_compactSpace
import Theorems.hex_bf.hex_6b.Thm_GroundTheory_Automorphic_lintegral_ANK_of_KB
import Theorems.hex_5f.hex_ad.Thm_GroundTheory_Automorphic_exists_eq_smul_haarGLComplex
import Theorems.hex_ea.hex_94.Thm_GroundTheory_Automorphic_lintegral_haarGLComplex_iwasawa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n]
namespace GroundTheory.Automorphic
theorem _root_.solution (μG : Measure (GL n ℂ)) [μG.IsHaarMeasure]
    (μK : Measure (unitaryGroup n ℂ)) [μK.IsHaarMeasure]
    (μA : Measure (diagPosSubgroup n ℂ)) [μA.IsHaarMeasure]
    (μN : Measure (upperUnipotentSubgroup n ℂ)) [μN.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : GL n ℂ → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ a, ∫⁻ u, ∫⁻ k, f (a * u * Unitary.toUnits k) ∂μK ∂μN ∂μA := by
  obtain ⟨s, hs, hG⟩ := exists_eq_smul_haarGLComplex μG
  haveI : μG.IsMulRightInvariant := by rw [hG]; infer_instance
  haveI := isInvInvariant_of_isMulRightInvariant μG
  haveI := isMulRightInvariant_of_compactSpace μK
  haveI := isInvInvariant_of_isMulRightInvariant μK
  let μB : Measure (upperPosSubgroup n ℂ) := Measure.haar
  obtain ⟨c, hc, h⟩ := lintegral_haarGLComplex_iwasawa
    (Measure.addHaar : Measure (Matrix n n ℂ)) μK μB
  refine lintegral_ANK_of_KB μA μN μB ⟨s * c, mul_ne_zero hs hc, fun f hf => ?_⟩
  rw [hG, lintegral_smul_measure, h f hf, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul, mul_assoc]
end GroundTheory.Automorphic
