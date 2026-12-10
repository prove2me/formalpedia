-- Prove2me | solution 1 for GlobalTheory.BirigidLift.lift_unique_of_additive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T10:18:26.070137+00:00
-- url     : https://prove2.me/submissions/5a2b1531-eae4-4e70-a98e-9293057de077

import Mathlib
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Theorems.hex_6d.hex_fe.Thm_GlobalTheory_BirigidLift_dual_ext
import Theorems.hex_1d.hex_45.Thm_GlobalTheory_BirigidLift_exists_hom
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_BirigidLift_additive_pull
import Theorems.hex_6e.hex_88.Thm_GlobalTheory_BirigidLift_pull_evc_eq
import Theorems.hex_a1.hex_20.Thm_GlobalTheory_BirigidLift_exists_dual_pair
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_83.hex_ed.Thm_GlobalTheory_AbDual_IsCorrForm_unique
import Theorems.hex_35.hex_93.Thm_GlobalTheory_AbDual_IsPerfect_swap
import Theorems.hex_88.hex_bf.Thm_GlobalTheory_AbDual_liftPt_left
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3b.hex_27.Thm_GlobalTheory_AlgGroupAdic_exists_hom
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_ee.hex_63.Thm_GlobalTheory_AutFin_Acts_unique
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_50.hex_ce.Thm_GlobalTheory_Cartier_IsDivOfForm_unique
import Theorems.hex_cd.hex_b8.Thm_GlobalTheory_Cartier_Presents_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_47.hex_b6.Thm_GlobalTheory_Chow_IsBlockHomogeneous_unique
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_CoverGlue_exists_hom
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Ex_OneGen_ThG_unique
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_e7.hex_9a.Thm_GlobalTheory_FlagTan_IsShift_unique
import Theorems.hex_1f.hex_36.Thm_GlobalTheory_FlagTan_IsVert_unique
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_9a.hex_99.Thm_GlobalTheory_Frames_Glue_dual_ext
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_GaugeHom_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_HeckeTate_IsPart_unique
import Theorems.hex_6b.hex_ad.Thm_GlobalTheory_HermLB_IsArithHeight_unique
import Theorems.hex_6c.hex_90.Thm_GlobalTheory_HermLB_IsSelfInter_unique
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_32.hex_79.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_HasPeriod_unique
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_Presents_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_bb.Thm_GlobalTheory_KernelYoneda_exists_hom
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_3c.hex_e6.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_fc.hex_0b.Thm_GlobalTheory_OneBasis_UnitGen_exists_hom
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_PairingFibre_exists_hom
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_PerfectPairing_Val_unique
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_Published_GrothendieckMessing_LiftHom_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_QBox_SV_unique
import Theorems.hex_b6.hex_e6.Thm_GlobalTheory_Reg_LiftUnique_exists_hom
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_f6.hex_3f.Thm_GlobalTheory_RelChart_dual_ext
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_RepUniq_exists_hom
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_30.hex_29.Thm_GlobalTheory_SS_ArcInf_Red_unique
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_15.hex_b9.Thm_GlobalTheory_SS_GI_Via_unique
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_6c.hex_1e.Thm_GlobalTheory_SqZero_dual_ext
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_50.hex_e1.Thm_GlobalTheory_TanBasisLocal_dual_ext
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaReal_UnivBasis_unique
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_unique
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_de.hex_2c.Thm_GlobalTheory_TripleExt_exists_hom
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_9b.hex_25.Thm_GlobalTheory_UU_FormalTorusPts_exists_hom
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_UU_RedOnto_Coords_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_UnifPoint_exists_hom
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_04.hex_6f.Thm_GlobalTheory_WeightScale_AddsByLaws_unique
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_ZH_GradedCharts_exists_hom
import Theorems.hex_35.hex_69.Thm_GlobalTheory_ZH_IsoCone_exists_hom
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_ZJ_GenericTorus_Rel_unique
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_IsLift_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_ZM_UnivProp_TBy_unique
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.Cris GlobalTheory.DeRham
  GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BirigidLift
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {κ : DividedPowers I} {π : R →+* R₀}
  {A B : Over (Sp R)} [GrpObj A] [GrpObj B] {A₀ B₀ : Over (Sp R₀)} [GrpObj A₀] [GrpObj B₀]
  {i : A₀.left ⟶ A.left} {j : B₀.left ⟶ B.left} {l : (A₀ ⊗ B₀).left ⟶ (A ⊗ B).left} {g g' : ℕ}
namespace GlobalTheory.BirigidLift
theorem _root_.solution (HG : GrothendieckMessing.LiftHom κ π) (HD : DualAbelianScheme)
    (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom) (hB : IsAbelianScheme B)
    (hg' : SmoothOfRelativeDimension g' B.hom) (h : IsGrpPullback A₀ A (spMap π) i)
    (k : IsGrpPullback B₀ B (spMap π) j) (l₁ : l ≫ (fst A B).left = (fst A₀ B₀).left ≫ i)
    (l₂ : l ≫ (snd A B).left = (snd A₀ B₀).left ≫ j) {P P' : LB (A ⊗ B).left} (hP : P.IsLB) (a₁ : IsAdditive P)
    (a₂ : IsAdditive (swap P)) (hP' : P'.IsLB) (a₁' : IsAdditive P') (a₂' : IsAdditive (swap P'))
    (e : LBIso (P.pull l) (P'.pull l)) : LBIso P P' := by
  obtain ⟨D, _, Q, D₀, _, d, m, hD, gD, q, q', kd, m₁, m₂, q₀, q₀'⟩ := exists_dual_pair HD hA hg h
  obtain ⟨x, _, ex⟩ := exists_hom q q'.additive hP a₁ a₂
  obtain ⟨x', _, ex'⟩ := exists_hom q q'.additive hP' a₁' a₂'
  have hP₀ := pull_isLB hP' l
  obtain ⟨b₁, b₂⟩ := additive_pull h k l₁ l₂ hP hP₀ e a₁ a₂
  obtain ⟨x₀, _, e₀⟩ := exists_hom q₀ q₀' hP₀ b₁ b₂
  have red : ∀ y : B ⟶ D, CechPic.pull l (evc q.isLB (fst A B) (snd A B ≫ y)) = cls _ hP₀ →
      j ≫ y.left = x₀.left ≫ d := fun y hy ↦ by
    have w : (j ≫ y.left) ≫ D.hom = B₀.hom ≫ spMap π := by rw [Category.assoc, Over.w y, k.1.w]
    have ey : j ≫ y.left = (liftPt kd B₀.hom _ w).left ≫ d := (liftPt_left kd _ _ w).symm
    have : (liftPt kd B₀.hom _ w : B₀ ⟶ D₀) = x₀ := dual_ext q₀ <|
      (pull_evc_eq l₁ l₂ m₁ m₂ q.isLB q₀.isLB (x' := (liftPt kd B₀.hom _ w : B₀ ⟶ D₀)) ey).symm.trans
        (hy.trans e₀)
    rw [← this]
    exact ey
  obtain rfl : x = x' := HG.unique k hB hg' kd hD gD x₀
    (red x (by rw [← ex, ← cls_pull hP l (pull_isLB hP l)]; exact (cls_eq_iff _ _).2 e))
    (red x' (by rw [← ex', ← cls_pull hP' l hP₀]))
  exact (cls_eq_iff hP hP').1 (ex.trans ex'.symm)
end GlobalTheory.BirigidLift
