-- Prove2me | solution 2 for PositivityTheory.Groth.class_product_irreducible_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:30:41.878532+00:00
-- url     : https://prove2.me/submissions/d64f6dca-8842-40b6-9408-99bf42414791

import Definitions.hex_9e.hex_17.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_d7.hex_65.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_df.hex_9e.Thm_PositivityTheory_Groth_mulR_zero_right
import Theorems.hex_f6.hex_bd.Thm_PositivityTheory_Groth_mulR_add_right
import Theorems.hex_16.hex_37.Thm_PositivityTheory_Groth_class_subsingleton
import Theorems.hex_40.hex_e1.Thm_PositivityTheory_Groth_class_additive_exact
import Theorems.hex_4c.hex_8f.Thm_PositivityTheory_Groth_induction_length
import Theorems.hex_ec.hex_58.Thm_P2M_PositivityTheory_Groth_prod__ses_right_a931e02a93f5
import Theorems.hex_b1.hex_98.Thm_PositivityTheory_Groth_class_product_zero_right
import Theorems.hex_ce.hex_71.Thm_PositivityTheory_Groth_class_product_irreducibles
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_of_surjective
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_20.hex_87.Thm_GlobalTheory_ProdLength_hasFiniteLength_of_injective
import Theorems.hex_af.hex_05.Thm_GlobalTheory_SmGL_IrrRep_hasFiniteLength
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
open PositivityTheory PositivityTheory.Groth
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {r t : ℕ}
namespace PositivityTheory.Groth
theorem _root_.solution {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π₁ : Representation ℂ (GL (Fin r) k) V) (s₁ : IsSmooth π₁) (i₁ : π₁.IsIrreducible)
    (π₂ : Representation ℂ (GL (Fin t) k) W) (s₂ : IsSmooth π₂) (h₂ : HasFiniteLength π₂) :
    cl0 (prod₂ π₁ π₂) = mulR (cl0 π₁) (cl0 π₂) := by
  have hBZ := GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness
  have hf₁ : HasFiniteLength π₁ := (⟨V, π₁, s₁, i₁⟩ : IrrRep (GL (Fin r) k)).hasFiniteLength
  refine induction_length (fun Y _ _ τ => IsSmooth τ → HasFiniteLength τ →
      cl0 (prod₂ π₁ τ) = mulR (cl0 π₁) (cl0 τ)) ?_ ?_ ?_ π₂ s₂ h₂ s₂ h₂
  · intro Y _ _ _ τ _ _
    rw [class_product_zero_right, class_subsingleton τ, mulR_zero_right]
  · intro Y _ _ τ hs hi _ _
    exact class_product_irreducibles π₁ τ s₁ i₁ hs hi
  · intro A B C _ _ _ _ _ _ α β γ i q hi hq he hsβ hfβ hα hγ _ _
    have hsα : IsSmooth α := (IsSubquotient.of_injective i hi).isSmooth hsβ
    have hsγ : IsSmooth γ := (IsSubquotient.of_surjective q hq).isSmooth hsβ
    have hfα : HasFiniteLength α := GlobalTheory.ProdLength.hasFiniteLength_of_injective i hi hfβ
    have hfγ : HasFiniteLength γ := GlobalTheory.JacquetBlocks.hasFiniteLength_of_surjective q hq hfβ
    obtain ⟨I, Q, hI, hQ, hE⟩ := prod₂_ses_right π₁ i q hi hq he s₁ hsβ
    rw [class_additive_exact I Q hI hQ hE (GlobalTheory.ProdLength.prod₂_hasFiniteLength hBZ k r t V B π₁ β hf₁ hfβ s₁ hsβ),
      hα hsα hfα, hγ hsγ hfγ, ← mulR_add_right, ← class_additive_exact i q hi hq he hfβ]
end PositivityTheory.Groth
