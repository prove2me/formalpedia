-- Prove2me | solution 1 for GlobalTheory.MidIrr.exists_smIrr_subquotient_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:01:13.611405+00:00
-- url     : https://prove2.me/submissions/12d6e9b0-4e42-4f26-b7d1-7bdd537ebf21

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_79.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalBlockLeviSemisimpleStatement
import Definitions.hex_7f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestrictionStatement
import Definitions.hex_90.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientRestriction
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_5a.hex_27.Thm_GlobalTheory_JacquetBlocks_hasFiniteLength_twist_iff
import Theorems.hex_44.hex_78.Thm_GlobalTheory_LeviFactor_FinFixed_comp
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_2b.hex_9b.Thm_GlobalTheory_SmGL_isSmooth_jacU
import Theorems.hex_91.hex_e9.Thm_GlobalTheory_T_cuspidal_block_levi_semisimple
import Theorems.hex_6a.hex_0c.Thm_GlobalTheory_T_subquotient_semisimple_restriction
import Theorems.hex_14.hex_60.Thm_GlobalTheory_Whittaker_IsGeneric_of_injective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac GlobalTheory.CuspBlock
noncomputable section
open GlobalTheory GlobalTheory.MidIrr
namespace GlobalTheory.MidIrr
theorem _root_.solution : GlobalTheory.Published.BernsteinZelevinskyFiniteness →
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (N l n : ℕ) (h : l + n ≤ N)
    (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GL (Fin N) k) V), IsSmooth π → HasFiniteLength π →
    ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (Q : Representation ℂ (GL (Fin n) k) W),
      IsSubquotient Q ((jacU (tripPlace h) π).comp (midHom k l n N)) →
    ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (η : Representation ℂ (GL (Fin n) k) Y) (f : Q.IntertwiningMap η), f ≠ 0 →
      ∃ ρ : GlobalTheory.CuspRep.SmIrr (GL (Fin n) k), IsSubquotient ρ.ρ ((jacU (tripPlace h) π).comp (midHom k l n N)) ∧
        ∃ g : ρ.ρ.IntertwiningMap η, g ≠ 0 := by
  intro hBZ k _ _ _ _ N l n h V _ _ π hπ hfl W _ _ Q hQ Y _ _ η f hf
  set e := tripPlace h with he
  have hL : HasFiniteLength (jacU e π) :=
    (GlobalTheory.JacquetBlocks.hasFiniteLength_twist_iff (jacU e π) (deltaHalf k _)⁻¹).1
      ((hBZ k).2.1 _ _ _ e V π hπ hfl)
  have hsm : IsSmooth ((jacU e π).comp (midHom k l n N)) :=
    isSmooth_comp (isSmooth_jacU e hπ) _ (continuous_mulSingle (A := fun j : Fin 3 => GL (Fin (tripSizes l n N j)) k) 1)
  obtain ⟨S, p, hp⟩ := hQ
  let F : S.toRepresentation.IntertwiningMap η := f.comp p
  have hF : F ≠ 0 := by
    intro h0
    apply hf
    ext w
    obtain ⟨x, rfl⟩ := hp w
    exact congrArg (fun G : S.toRepresentation.IntertwiningMap η => G x) h0
  obtain ⟨R, hRi, hRle⟩ := GlobalTheory.T.subquotient_semisimple_restriction _ _ (midHom k l n N) _ (jacU e π) hL
    (fun Z _ _ τ hτ hi => GlobalTheory.T.cuspidal_block_levi_semisimple hBZ k l n N Z τ (hτ.isSmooth (isSmooth_jacU e hπ)) hi) S Y η F hF

  let T : Subrepresentation S.toRepresentation :=
    ⟨R.toSubmodule.comap F.toLinearMap, fun g x hx => by
      show F (S.toRepresentation g x) ∈ R.toSubmodule
      rw [F.isIntertwining]
      exact R.apply_mem_toSubmodule g hx⟩
  let q : T.toRepresentation.IntertwiningMap R.toRepresentation :=
    ⟨(F.toLinearMap.restrict (p := T.toSubmodule) (q := R.toSubmodule) fun x hx => hx), fun g => by
      ext x
      exact F.isIntertwining _ _ g x⟩
  have hq : Function.Surjective q := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx⟩ := hRle hy
    exact ⟨⟨x, show F x ∈ R.toSubmodule from hx ▸ hy⟩, Subtype.ext hx⟩
  have h1 : IsSubquotient R.toRepresentation S.toRepresentation := ⟨T, q, hq⟩
  have h2 : IsSubquotient S.toRepresentation ((jacU e π).comp (midHom k l n N)) :=
    IsSubquotient.of_injective ⟨S.toSubmodule.subtype, fun g => rfl⟩ Subtype.val_injective
  have h3 := h1.trans h2
  refine ⟨⟨R.toSubmodule, R.toRepresentation, h3.isSmooth hsm, hRi⟩, h3,
    ⟨R.toSubmodule.subtype, fun g => rfl⟩, fun h0 => ?_⟩
  have hsub : Subsingleton R.toSubmodule := ⟨fun a b => by
    have ha := congrArg (fun G : R.toRepresentation.IntertwiningMap η => G a) h0
    have hb := congrArg (fun G : R.toRepresentation.IntertwiningMap η => G b) h0
    exact Subtype.ext ((ha.trans hb.symm : (a : Y) = b))⟩
  haveI : IsSimpleOrder (Subrepresentation R.toRepresentation) := hRi
  apply (bot_ne_top : (⊥ : Subrepresentation R.toRepresentation) ≠ ⊤)
  apply Subrepresentation.toSubmodule_injective
  exact Subsingleton.elim _ _
end GlobalTheory.MidIrr
