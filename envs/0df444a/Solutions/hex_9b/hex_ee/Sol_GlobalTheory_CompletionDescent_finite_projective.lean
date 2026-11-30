-- Prove2me | solution 1 for GlobalTheory.CompletionDescent.finite_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:01:14.472775+00:00
-- url     : https://prove2.me/submissions/4eed3788-9d2a-4da0-8092-a641c67a3678

import Mathlib
import Definitions.hex_64.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubsingletonOfAdicCompletionTensorStatement
import Definitions.hex_18.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOfLocalizationAndCompletionStatement
import Definitions.hex_f7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientFlatOfCompletionFlatStatement
import Definitions.hex_01.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulRegularTensorOfQuotientFlatStatement
import Definitions.hex_06.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionOfLocalizationFlatStatement
import Definitions.hex_78.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalizationProjectiveKernelFiniteStatement
import Definitions.hex_73.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionFlatKernelFiniteStatement
import Definitions.hex_c4.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjective
import Theorems.hex_4f.hex_49.Thm_GlobalTheory_T_completion_flat_kernel_finite
import Theorems.hex_29.hex_dd.Thm_GlobalTheory_T_finite_of_localization_and_completion
import Theorems.hex_1e.hex_ea.Thm_GlobalTheory_T_localization_projective_kernel_finite
import Theorems.hex_5d.hex_f6.Thm_GlobalTheory_T_quotient_flat_of_completion_flat
import Theorems.hex_21.hex_87.Thm_GlobalTheory_T_smul_regular_tensor_of_quotient_flat
import Theorems.hex_20.hex_a6.Thm_GlobalTheory_T_subsingleton_of_adic_completion_tensor
import Theorems.hex_5d.hex_60.Thm_GlobalTheory_T_torsion_of_localization_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.CompletionDescent
namespace GlobalTheory.CompletionDescent
theorem _root_.solution : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M], IsSMulRegular A f → IsSMulRegular M f → Module.Finite (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) → Module.Projective (Localization.Away f) (LocalizedModule (Submonoid.powers f) M) → Module.Finite (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) → Module.Projective (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) → Module.Finite A M ∧ Module.Projective A M := by
  intro A _ f M _ _ hA hM hfl hpl hfc hpc
  have hfin : Module.Finite A M := GlobalTheory.T.finite_of_localization_and_completion A f (GlobalTheory.T.subsingleton_of_adic_completion_tensor A f) M hfl hfc
  have hflat : Module.Flat A M := by
    have h3 := GlobalTheory.T.quotient_flat_of_completion_flat A f M inferInstance
    rw [Module.Flat.iff_rTensor_injective']
    intro I
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨k, hk⟩ := GlobalTheory.T.torsion_of_localization_flat A f M inferInstance I y hy
    have hI : IsSMulRegular I f := fun a b h => Subtype.ext (hA (congrArg Subtype.val h))
    have hreg := GlobalTheory.T.smul_regular_tensor_of_quotient_flat A f M hM h3 I hI
    exact (hreg.pow k) (show f ^ k • y = f ^ k • (0 : TensorProduct A I M) by rw [hk, smul_zero])
  obtain ⟨n, π, hπ⟩ := Module.Finite.exists_fin' A M
  have hK : Module.Finite A (LinearMap.ker π) :=
    GlobalTheory.T.finite_of_localization_and_completion A f (GlobalTheory.T.subsingleton_of_adic_completion_tensor A f) _ (GlobalTheory.T.localization_projective_kernel_finite A f M hpl n π hπ)
      (GlobalTheory.T.completion_flat_kernel_finite A f M hflat hpc n π hπ)
  have : Module.FinitePresentation A M :=
    Module.finitePresentation_of_surjective π hπ (Module.Finite.iff_fg.mp hK)
  exact ⟨hfin, Module.Flat.projective_of_finitePresentation⟩
end GlobalTheory.CompletionDescent
