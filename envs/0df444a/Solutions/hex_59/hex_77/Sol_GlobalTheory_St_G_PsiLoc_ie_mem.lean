-- Prove2me | solution 1 for GlobalTheory.St.G.PsiLoc.ie_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:39:51.190114+00:00
-- url     : https://prove2.me/submissions/9d9ca73c-7e55-46d4-ad2f-d45d6ceef0fc

import Mathlib
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralExtensionFiniteAdelesBasicProperties
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_7a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardAdditiveCharacterLocalNeOneSplitPrime
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_9d.hex_32.Thm_Formalism_UG_P_afsplitIE_tmul
import Theorems.hex_45.hex_27.Thm_Formalism_UG_P_afsplitI_mem_intAd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.PsiLoc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.St.G.PsiLoc
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {a : E ⊗[F] v.adicCompletion F} (ha : a ∈ intV E v) :
    Formalism.UG.P.afsplitIE v a ∈ OAd F E := by
  have hgen : ∀ y ∈ v.adicCompletionIntegers F,
      ((1 : E) ⊗ₜ[F] Formalism.UG.P.afsplitI v y : E ⊗[F] Ad F) ∈ OAd F E := fun y hy =>
    Subring.subset_closure (Or.inr ⟨⟨_, Formalism.UG.P.afsplitI_mem_intAd v y hy⟩, rfl⟩)
  induction ha using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨⟨y, hy⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩
    · rw [Formalism.UG.P.afsplitIE_tmul]
      have : (y ⊗ₜ[F] Formalism.UG.P.afsplitI v 1 : E ⊗[F] Ad F) =
          (y ⊗ₜ[F] (1 : Ad F)) * ((1 : E) ⊗ₜ[F] Formalism.UG.P.afsplitI v 1) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [this]
      exact mul_mem (Subring.subset_closure (Or.inl ⟨⟨y, hy⟩, rfl⟩)) (hgen 1 (one_mem _))
    · rw [Formalism.UG.P.afsplitIE_tmul]
      exact hgen y hy
  | zero => rw [map_zero]; exact zero_mem _
  | one =>
    rw [Algebra.TensorProduct.one_def, Formalism.UG.P.afsplitIE_tmul]
    exact hgen 1 (one_mem _)
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
end GlobalTheory.St.G.PsiLoc
