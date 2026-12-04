-- Prove2me | solution 1 for CompanionTheory.Groth.induction_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:45:29.381473+00:00
-- url     : https://prove2.me/submissions/30ae4560-2e7a-47a6-9b35-a7cc3bae7510

import Definitions.hex_f2.hex_fc.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ProdList
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Mathlib
import Definitions.hex_3c.hex_47.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskySegments_SegDefs
import Definitions.hex_2a.hex_e9.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SocleOfMultiplicityOne
import Definitions.hex_42.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentRepSplitIntertwiner
import Definitions.hex_6b.hex_1d.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_BernsteinZelevinskyFiniteness
import Definitions.hex_ad.hex_87.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_GrothendieckRingPolynomial_ClassProductIrreducibleLeft
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_20.hex_87.Thm_GlobalTheory_ProdLength_hasFiniteLength_of_injective
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_7a.hex_49.Thm_GroundTheory_Automorphic_hasFiniteLength_of_injective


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
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace CompanionTheory.Groth
theorem _root_.solution (P : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y], Representation ℂ G Y → Prop)
    (hzero : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] [Subsingleton Y] (σ : Representation ℂ G Y), P Y σ)
    (hirr : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ G Y), IsSmooth σ →
      σ.IsIrreducible → P Y σ)
    (hses : ∀ (A B C : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup C]
      [Module ℂ C] (α : Representation ℂ G A) (β : Representation ℂ G B) (γ : Representation ℂ G C)
      (i : α.IntertwiningMap β) (q : β.IntertwiningMap γ), Function.Injective i → Function.Surjective q →
      Function.Exact i q → IsSmooth β → HasFiniteLength β → P A α → P C γ → P B β)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (hs : IsSmooth ρ)
    (hf : HasFiniteLength ρ) : P V ρ := by
  obtain ⟨h1, h2⟩ := (hasFiniteLength_iff_wellFounded ρ).1 hf
  have hsub : ∀ S : Subrepresentation ρ, IsSmooth S.toRepresentation ∧ HasFiniteLength S.toRepresentation :=
    fun S => ⟨(IsSubquotient.of_injective (subIncl S) Subtype.val_injective).isSmooth hs,
      GlobalTheory.ProdLength.hasFiniteLength_of_injective (subIncl S) Subtype.val_injective hf⟩
  have key : ∀ S : Subrepresentation ρ, P _ S.toRepresentation := by
    intro S
    induction S using WellFoundedLT.induction with
    | ind S ih =>
    rcases eq_or_ne S ⊥ with rfl | hS
    · have : Subsingleton (⊥ : Subrepresentation ρ).toSubmodule :=
        inferInstanceAs (Subsingleton (⊥ : Submodule ℂ V))
      exact hzero _ _
    obtain ⟨T, -, hT⟩ := exists_le_covBy_of_lt (bot_lt_iff_ne_bot.2 hS)
    let i : T.toRepresentation.IntertwiningMap S.toRepresentation :=
      ⟨Submodule.inclusion hT.le, fun _ => rfl⟩
    let q : S.toRepresentation.IntertwiningMap (subQuot S T) := ⟨Submodule.mkQ _, fun _ => rfl⟩
    have hq : Function.Surjective q := Submodule.Quotient.mk_surjective _
    have hex : Function.Exact i q := by
      intro y
      refine ⟨fun hy => ⟨⟨y.1, (Submodule.Quotient.mk_eq_zero (T.toSubmodule.comap S.toSubmodule.subtype)).1 hy⟩,
        rfl⟩, ?_⟩
      rintro ⟨x, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero (T.toSubmodule.comap S.toSubmodule.subtype)).2 x.2
    have hsq : IsSmooth (subQuot S T) :=
      ((IsSubquotient.of_surjective q hq).trans
        (IsSubquotient.of_injective (subIncl S) Subtype.val_injective)).isSmooth hs
    exact hses _ _ _ _ _ _ i q (Submodule.inclusion_injective hT.le) hq hex (hsub S).1 (hsub S).2 (ih T hT.lt)
      (hirr _ _ hsq (isIrreducible_subQuot hT))
  let z : Representation.IntertwiningMap ρ (Representation.trivial ℂ G PUnit) :=
    { toLinearMap := 0, isIntertwining' := fun _ => by ext }
  refine hses _ _ _ _ ρ _ (topEquiv ρ).toIntertwiningMap z (topEquiv ρ).injective
    (fun _ => ⟨0, Subsingleton.elim _ _⟩) ?_ hs hf (key ⊤) (hzero _ _)
  intro y
  exact ⟨fun _ => (topEquiv ρ).surjective y, fun _ => Subsingleton.elim _ _⟩
end CompanionTheory.Groth
