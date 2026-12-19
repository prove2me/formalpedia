-- Prove2me | solution 2 for CompanionTheory.Groth.class_parabolic_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:33:00.305367+00:00
-- url     : https://prove2.me/submissions/8732265f-3b8a-4a31-b210-7f63cbf44e86

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Mathlib
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_ad.hex_87.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_5e.hex_6b.Thm_CompanionTheory_Groth_mulR_zero_left
import Theorems.hex_80.hex_0a.Thm_CompanionTheory_Groth_mulR_add_left
import Theorems.hex_a7.hex_5b.Thm_CompanionTheory_Groth_class_subsingleton
import Theorems.hex_d8.hex_70.Thm_CompanionTheory_Groth_class_additive_exact
import Theorems.hex_b2.hex_93.Thm_CompanionTheory_Groth_induction_length
import Theorems.hex_5d.hex_eb.Thm_P2M_CompanionTheory_Groth_prod__ses_left_a3daa89aca36
import Theorems.hex_86.hex_0b.Thm_CompanionTheory_Groth_class_product_zero_left
import Theorems.hex_f4.hex_04.Thm_CompanionTheory_Groth_class_product_irreducible_left
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_of_surjective
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_20.hex_87.Thm_GlobalTheory_ProdLength_hasFiniteLength_of_injective
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_7a.hex_49.Thm_GroundTheory_Automorphic_hasFiniteLength_of_injective
import Theorems.hex_59.hex_85.Thm_GroundTheory_Automorphic_hasFiniteLength_of_surjective
import Theorems.hex_ef.hex_8b.Thm_P2M_GlobalTheory_ProdLength_prod__hasFiniteLength_8e022a2cd153


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false
open CompanionTheory CompanionTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
namespace CompanionTheory.Groth
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GL (Fin r) k) V) (π₂ : Representation ℂ (GL (Fin t) k) W)
    (h₁ : HasFiniteLength π₁) (h₂ : HasFiniteLength π₂) (s₁ : IsSmooth π₁) (s₂ : IsSmooth π₂) :
    cl0 (prod₂ π₁ π₂) = mulR (cl0 π₁) (cl0 π₂) := by
  have hBZ := GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness
  refine induction_length (fun Y _ _ ρ => IsSmooth ρ → HasFiniteLength ρ →
      cl0 (prod₂ ρ π₂) = mulR (cl0 ρ) (cl0 π₂)) ?_ ?_ ?_ π₁ s₁ h₁ s₁ h₁
  · intro Y _ _ _ ρ _ _
    rw [class_product_zero_left, class_subsingleton ρ, mulR_zero_left]
  · intro Y _ _ ρ hs hi _ _
    exact class_product_irreducible_left ρ hs hi π₂ s₂ h₂
  · intro A B C _ _ _ _ _ _ α β γ i q hi hq he hsβ hfβ hα hγ _ _
    have hsα : IsSmooth α := (IsSubquotient.of_injective i hi).isSmooth hsβ
    have hsγ : IsSmooth γ := (IsSubquotient.of_surjective q hq).isSmooth hsβ
    have hfα : HasFiniteLength α := GlobalTheory.ProdLength.hasFiniteLength_of_injective i hi hfβ
    have hfγ : HasFiniteLength γ := GlobalTheory.JacquetBlocks.hasFiniteLength_of_surjective q hq hfβ
    obtain ⟨I, Q, hI, hQ, hE⟩ := prod₂_ses_left π₂ i q hi hq he hsβ s₂
    rw [class_additive_exact I Q hI hQ hE (GlobalTheory.ProdLength.prod₂_hasFiniteLength hBZ k r t B W β π₂ hfβ h₂ hsβ s₂),
      hα hsα hfα, hγ hsγ hfγ, ← mulR_add_left, ← class_additive_exact i q hi hq he hfβ]
end CompanionTheory.Groth
