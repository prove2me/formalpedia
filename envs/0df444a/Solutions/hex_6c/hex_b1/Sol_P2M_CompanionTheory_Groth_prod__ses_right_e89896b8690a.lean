-- Prove2me | solution 1 for P2M_CompanionTheory_Groth_prod__ses_right_e89896b8690a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:20:49.661628+00:00
-- url     : https://prove2.me/submissions/c7ca7ee3-7d92-4252-866f-70d7083ad108

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Mathlib
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_ad.hex_87.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_fc.hex_ab.Thm_CompanionTheory_Groth_continuous_levi_pair
import Theorems.hex_15.hex_5e.Thm_CompanionTheory_Groth_parInd_ses
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_SmGL_isSmooth_extTensor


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
theorem _root_.solution {X A B C : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup C] [Module ℂ C] (ρ : Representation ℂ (GL (Fin r) k) X)
    {α : Representation ℂ (GL (Fin t) k) A} {β : Representation ℂ (GL (Fin t) k) B}
    {γ : Representation ℂ (GL (Fin t) k) C}
    (i : α.IntertwiningMap β) (q : β.IntertwiningMap γ) (hi : Function.Injective i)
    (hq : Function.Surjective q) (he : Function.Exact i q) (hρ : IsSmooth ρ) (hβ : IsSmooth β) :
    ∃ (I : (prod₂ ρ α).IntertwiningMap (prod₂ ρ β)) (Q : (prod₂ ρ β).IntertwiningMap (prod₂ ρ γ)),
      Function.Injective I ∧ Function.Surjective Q ∧ Function.Exact I Q := by
  let s := (leviTwo k (Fin r) (Fin t)).symm.toMonoidHom
  have hi' : Function.Injective (compMap (extR ρ i) s) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ hi
  have hq' : Function.Surjective (compMap (extR ρ q) s) := LinearMap.lTensor_surjective X hq
  have he' : Function.Exact (compMap (extR ρ i) s) (compMap (extR ρ q) s) :=
    lTensor_exact X (f := i.toLinearMap) (g := q.toLinearMap) he hq
  obtain ⟨h1, h2, h3⟩ := parInd_ses (two (stdSum (rfl : r + t = r + t))) _ _ hi' hq' he'
    (isSmooth_comp (isSmooth_extTensor hρ hβ) _ continuous_levi_pair)
  exact ⟨_, _, h1, h2, h3⟩
end CompanionTheory.Groth
