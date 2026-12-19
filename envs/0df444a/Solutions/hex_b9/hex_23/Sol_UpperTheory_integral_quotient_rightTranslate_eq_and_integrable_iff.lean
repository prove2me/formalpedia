-- Prove2me | solution 1 for UpperTheory.integral_quotient_rightTranslate_eq_and_integrable_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T00:54:35.183851+00:00
-- url     : https://prove2.me/submissions/07e25cfe-d27f-4ab7-ac3e-31c7ca394c9b

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_45.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HkSum
import Definitions.hex_81.hex_23.Def_Development_AutomorphicArithmetic_WhittakerHecke_IntegralQuotientRightTranslateEqAndIntegrableIff
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_b6.hex_62.Thm_GroundTheory_Automorphic_RightCosetSpace_measurePreserving_rightMul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin GlobalTheory.LFun Formalism.UG Formalism.UG.P
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW
namespace UpperTheory
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] (r : ℕ) (h : GA E r → ℂ), AutomorphicForm.IsLeftInvariant h → ∀ g ∈ normOneGL E r,
      (∫ y : RightCosetSpace (rationalGLOne E r), h (((Quotient.out y : normOneGL E r) : GA E r) * g) ∂(quotientMeasure (rationalGLOne E r) (mu1 E r)) = ∫ y : RightCosetSpace (rationalGLOne E r), h ((Quotient.out y : normOneGL E r) : GA E r) ∂(quotientMeasure (rationalGLOne E r) (mu1 E r))) ∧
      (Integrable (fun y : RightCosetSpace (rationalGLOne E r) => h (((Quotient.out y : normOneGL E r) : GA E r) * g)) (quotientMeasure (rationalGLOne E r) (mu1 E r)) ↔ Integrable (fun y : RightCosetSpace (rationalGLOne E r) => h ((Quotient.out y : normOneGL E r) : GA E r)) (quotientMeasure (rationalGLOne E r) (mu1 E r))) := by
  intro E _ _ r h hh g hg
  have e1 : (fun y : RightCosetSpace (rationalGLOne E r) => h ((Quotient.out y : normOneGL E r) : GA E r)) =
      CuspidalSpectrum.cuspQuot hh := by
    funext y
    conv_rhs => rw [← Quotient.out_eq y]
    rfl
  have e2 : (fun y : RightCosetSpace (rationalGLOne E r) => h (((Quotient.out y : normOneGL E r) : GA E r) * g)) =
      CuspidalSpectrum.cuspQuot hh ∘ rightMul (rationalGLOne E r) ⟨g, hg⟩ := by
    funext y
    conv_rhs => rw [← Quotient.out_eq y]
    rfl
  have hm := measurePreserving_rightMul (Γ := rationalGLOne E r) (mu1 E r) ⟨g, hg⟩
  have he : MeasurableEmbedding (rightMul (rationalGLOne E r) ⟨g, hg⟩) :=
    (rightMulHomeomorph (rationalGLOne E r) ⟨g, hg⟩).measurableEmbedding
  rw [e1, e2]
  exact ⟨hm.integral_comp he _, hm.integrable_comp_emb he⟩
end UpperTheory
