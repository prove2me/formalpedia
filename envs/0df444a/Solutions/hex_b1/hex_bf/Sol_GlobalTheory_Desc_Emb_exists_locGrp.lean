-- Prove2me | solution 1 for GlobalTheory.Desc.Emb.exists_locGrp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:06:34.014477+00:00
-- url     : https://prove2.me/submissions/278d9d64-9577-4f7f-9d18-0a0e5c6834d0

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_60.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldPt
import Definitions.hex_cb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFaithfullyFlatFactorThroughLocalSchemeStatement
import Definitions.hex_04.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenOfSaturatedLocalSchemeBaseChangeStatement
import Definitions.hex_a1.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackOfOpenBaseChangeEqPreimageStatement
import Definitions.hex_51.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeAwayOfAtPrimeStatement
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothNhdsOfSmoothOverLocalSchemeStatement
import Definitions.hex_fb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpUnitsAndInversesAgreeOfLawsAgreeStatement
import Definitions.hex_63.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartGrpLawAgreesWithAbelianSchemeLawStatement
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyOfFiniteTypeNearGenerisationOfPointStatement
import Definitions.hex_46.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDescentMorphismToLocalSchemeStatement
import Definitions.hex_14.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSpreadMorphismBasicOpenAgreeFlatStatement
import Definitions.hex_73.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjOfLawUnitInverseAgreeAwayStatement
import Definitions.hex_0a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSmoothGroupOverNbhd
import Theorems.hex_c9.hex_89.Thm_GlobalTheory_Desc_Spread_exists_grp_near
import Theorems.hex_5d.hex_9d.Thm_GlobalTheory_Desc_Spread_isPullback_of_mono
import Theorems.hex_1b.hex_84.Thm_GlobalTheory_Desc_Spread_exists_open
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3c.hex_a7.Thm_GlobalTheory_KTrivGlob_exists_open
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_38.hex_b8.Thm_GlobalTheory_LocDerExt_sep
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_96.hex_32.Thm_GlobalTheory_SecLift_exists_open
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_60.hex_83.Thm_GlobalTheory_T_chart_grpLaw_agrees_with_abelian_scheme_law
import Theorems.hex_97.hex_47.Thm_GlobalTheory_T_exists_faithfullyFlat_factor_through_local_scheme
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_b2.hex_de.Thm_GlobalTheory_TorusImage_exists_open
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_UT_CoefVal_sep
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_d4.Thm_GlobalTheory_ZJ_GenericSplit_exists_open
import Theorems.hex_ce.hex_59.Thm_GlobalTheory_ZJ_TestNorm_IsLift_centre
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.Desc
open Spread
namespace GlobalTheory.Desc
namespace Emb
theorem _root_.solution : ∀ (σ : Setup) (E : Emb σ), σ.Common → ∀ x : Sp σ.R, ∃ g : σ.R, g ∉ x.asIdeal ∧ ∃ (H : Over (Sp (Localization.Away g))) (_ : GrpObj H) (h : H.left ⟶ E.P), E.LocGrp g H h ∧ ∀ z : E.P, z ∈ E.U → x.asIdeal ≤ (E.p z).asIdeal → (E.p z).asIdeal ≤ x.asIdeal → z ∈ Set.range h := by
  intro σ E hC x
  have hx : spMap (σ.ρ x) (closedPoint _) = x := by rw [← σ.hρ]; exact (σ.C x).centre
  obtain ⟨ξ', hξ, _, _, _⟩ := GlobalTheory.T.exists_faithfullyFlat_factor_through_local_scheme _ (σ.C x).R (spMap (σ.ρ x)) x hx
    ((HasRingHomProperty.Spec_iff (P := @Flat)).2 (σ.flat x))
  obtain ⟨V, hs, hq, hA, hU, e, he, pb⟩ := exists_open σ E hC x ξ' hξ
  have := E.sep
  have hιA : IsOpenImmersion E.ιA := MorphismProperty.of_isPullback (P := @IsOpenImmersion) E.cartA.flip inferInstance
  let i : σ.A.left ⟶ V.toScheme := IsOpenImmersion.lift V.ι E.ιA (by rwa [Scheme.Opens.range_ι])
  have hi : i ≫ V.ι = E.ιA := IsOpenImmersion.lift_fac _ _ _
  have pA : IsPullback i σ.A.hom (V.ι ≫ E.p) (awayMap σ.f) := isPullback_of_mono (hi ▸ E.cartA)
  obtain ⟨g, hg, H, _, h, ph, hm⟩ := exists_grp_near σ.R σ.f σ.hf x _ _ ξ' ‹_› ‹_› ‹_› (V.ι ≫ E.p) hs hq inferInstance σ.A σ.ab.comm
    (σ.C x).G i e pA (by rwa [hξ]) (fun T t₁ t₂ a b a' b' h₁ h₂ => by
      rw [← cancel_mono V.ι, Category.assoc, Category.assoc, he, hi]
      refine GlobalTheory.T.chart_grpLaw_agrees_with_abelian_scheme_law σ E x T t₁ t₂ a b a' b' ?_ ?_
      · rw [← he, ← hi, reassoc_of% h₁]
      · rw [← he, ← hi, reassoc_of% h₂])
  have : IsOpenImmersion h := MorphismProperty.of_isPullback (P := @IsOpenImmersion) ph.flip inferInstance
  refine ⟨g, hg, H, inferInstance, h ≫ V.ι, ⟨MorphismProperty.of_isPullback (P := @Smooth) ph hs,
    MorphismProperty.of_isPullback (P := @QuasiCompact) ph hq, inferInstance, by rw [Category.assoc, ph.w],
    fun T t₁ t₂ a b a' b' h₁ h₂ => ?_⟩, fun z hz h₁ h₂ => ?_⟩
  · rw [← hi, ← Category.assoc, ← Category.assoc, cancel_mono] at h₁ h₂ ⊢
    exact hm T t₁ t₂ a b a' b' h₁ h₂
  · have hz' : E.p z = x := PrimeSpectrum.ext (le_antisymm h₂ h₁)
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := E.p) (g := spMap (σ.ρ x)) z (closedPoint _)
      (hz'.trans hx.symm)
    have hV : z ∈ V := hw ▸ hU w (hw ▸ hz)
    obtain ⟨u, hu⟩ : x ∈ Set.range (awayMap g) := by
      change x ∈ Set.range (PrimeSpectrum.comap (algebraMap σ.R (Localization.Away g)))
      rw [PrimeSpectrum.localization_away_comap_range _ g]
      exact hg
    obtain ⟨v, hv, -⟩ := Scheme.exists_preimage_of_isPullback ph (⟨z, hV⟩ : V.toScheme) u (by
      rw [hu]; exact (Scheme.Hom.comp_apply _ _ _).trans hz')
    exact ⟨v, by rw [Scheme.Hom.comp_apply, hv]; rfl⟩
end Emb
end GlobalTheory.Desc
