-- Prove2me | solution 1 for GlobalTheory.GlobalAllLevels.dominates_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:08:05.516727+00:00
-- url     : https://prove2.me/submissions/16e82678-0fb6-424f-8751-076e319afdc5

import Mathlib
import Definitions.hex_0c.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostRootComplexEqPmSqrt
import Definitions.hex_10.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelDominatedOfMapToBaseModel
import Definitions.hex_f3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlobalModelOfLocalModels
import Definitions.hex_72.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTransitionMapRaisedModels
import Definitions.hex_30.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelDescentCoefficientField
import Definitions.hex_c0.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNormalModelAboveFiniteCover
import Definitions.hex_3d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModelBaseChangeOverring
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_be.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePoints
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_59.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSysGlobalModels
import Theorems.hex_5f.hex_bb.Thm_GlobalTheory_GlobalAllLevels_dominates_of_above
import Theorems.hex_72.hex_fe.Thm_GlobalTheory_GlobalAllLevels_sabMap_w
import Theorems.hex_92.hex_08.Thm_GlobalTheory_GlobalAllLevels_above_of_isTransition
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_98.hex_3c.Thm_GlobalTheory_ClosedPol_spMap_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_2f.hex_17.Thm_GlobalTheory_ConjPermutes_spMap_comp
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_d2.hex_a6.Thm_GlobalTheory_Ex_UnifModel_spMap_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_8d.hex_b6.Thm_GlobalTheory_FamilyModel_spMap_comp
import Theorems.hex_1e.hex_20.Thm_GlobalTheory_FieldModel_spMap_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_7c.Thm_GlobalTheory_FrameCmp_spMap_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_1f.hex_99.Thm_GlobalTheory_GenericSpread_spMap_comp
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_71.hex_a4.Thm_GlobalTheory_KS_KerZero_spMap_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_39.hex_a7.Thm_GlobalTheory_LevUniq_map_to_univ_unique
import Theorems.hex_e4.hex_9b.Thm_GlobalTheory_LevelCover_sab_cancel
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_LevelCover_sab_comp
import Theorems.hex_73.hex_c4.Thm_GlobalTheory_LevelCover_sec_cancel
import Theorems.hex_12.hex_b1.Thm_GlobalTheory_LevelCover_sec_pow
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_61.hex_1a.Thm_GlobalTheory_LevelTheta_spMap_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ef.hex_6d.Thm_GlobalTheory_ModFam_sec_cancel
import Theorems.hex_ca.hex_c1.Thm_GlobalTheory_Models_Cpt_openImmersion_comp_structure_eq_generic
import Theorems.hex_01.hex_1a.Thm_GlobalTheory_Models_Domination_eq_of_overring
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_69.hex_d3.Thm_GlobalTheory_ObjComp_sec_cancel
import Theorems.hex_43.hex_80.Thm_GlobalTheory_PelTangent_spMap_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_58.hex_40.Thm_GlobalTheory_PolSpread_spMap_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_08.hex_29.Thm_GlobalTheory_RaisedDescends_mono_spMap_of_isDedFrac
import Theorems.hex_0e.hex_01.Thm_GlobalTheory_RaisedTransition_mono_spMap_of_isDedFrac
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_RedPts_spMap_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_9a.hex_4d.Thm_GlobalTheory_SS_LawDef_j_comm
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_f0.hex_bb.Thm_GlobalTheory_SS_StrictGrp_j_comm
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_a3.hex_20.Thm_GlobalTheory_SS_Translates_j_comm
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_fe.hex_2f.Thm_GlobalTheory_Specialise_HasCoords_spMap_comp
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_15.hex_8d.Thm_GlobalTheory_SplitReduction_spMap_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_ThetaCrit_spMap_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_07.hex_89.Thm_GlobalTheory_TopOfFamily_spMap_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_6a.hex_ae.Thm_GlobalTheory_ZH_TestMap_spMap_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_57.hex_c1.Thm_GlobalTheory_ZM_CoordChart_spMap_comp
import Theorems.hex_d6.hex_b9.Thm_GlobalTheory_ZM_GenericTrdeg_spMap_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_1c.hex_fc.Thm_GlobalTheory_ZM_NearBuild_spMap_comp
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_7f.hex_e8.Thm_GlobalTheory_ZM_UnivProp_spMap_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws
import Theorems.hex_42.hex_6c.Thm_GlobalTheory_isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.Models GlobalTheory.Models.Domination
open GlobalTheory GlobalTheory.GlobalAllLevels
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
variable {l₁ l : Level H} {Xo₁ : Moduli D l₁} {Xo : Moduli D l} {c₁ : Coeff l₁} {c : Coeff l}
namespace GlobalTheory.GlobalAllLevels
theorem _root_.solution {O₁ O V₁ V : Type} [CommRing O₁] [CommRing O] [CommRing V₁] [CommRing V]
    {β₁ : O₁ →+* c₁.F} {β₁' : V₁ →+* c₁.F} {β : O →+* c.F} {β' : V →+* c.F}
    (Y₁ : Model Xo₁ c₁ β₁) (Y₁' : Model Xo₁ c₁ β₁') (Y : Model Xo c β) (Y' : Model Xo c β')
    (k : c₁.F →+* c.F) (b₀ : O₁ →+* O) (b₁ : O₁ →+* V₁) (b : O →+* V) (e : V₁ →+* V)
    (hβ₁ : IsDedFrac β₁) (hβ₁' : IsDedFrac β₁') (hβ : IsDedFrac β) (hβ' : IsDedFrac β')
    (hb₁ : β₁'.comp b₁ = β₁) (hb : β'.comp b = β) (he : β'.comp e = k.comp β₁') (hb₀ : β.comp b₀ = k.comp β₁)
    {r : Xo.XF c ⟶ Xo₁.XF c₁} {ν : SABMap Y.oF.t Y₁.oF.t r} (hr : r ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap k)
    (hl : LevComp Y.oF Y₁.oF r ν) (A : (ofModel Y).Above (ofModel Y₁) b₀ r ν) (hD : Dominates Y₁ Y₁' b₁)
    {π : Y'.X ⟶ Y₁'.X} (hT : IsTransition Y₁' Y' e π) : Dominates Y Y' b := by
  obtain ⟨L₁, L₂, L₃, -⟩ := GlobalTheory.allSixLaws
  obtain ⟨r₀, ν₀, hl₀, ⟨a₀⟩⟩ := above_of_isTransition hT
  obtain ⟨f₁, t₁, p₁, p₂, -, hf₁, hφ₁⟩ := hD
  obtain ⟨ν', hν'⟩ := LevelCover.sab_cancel Y'.m0.toSABMap Y.m0.toSABMap (𝟙 _) (Category.id_comp _)
  have η₁ : ∀ x, (Y.oF.eta x).left ≫ ν'.φ = 𝟙 _ ≫ (Y'.oF.eta x).left := fun x =>
    LevelCover.sec_cancel ν' Y'.m0.toSABMap _ _ (by
      rw [hν', Category.id_comp]; exact (Y.m0.eta x).trans (Y'.m0.eta x).symm)
  have η₂ : ∀ x, (Y.oF.etaA x).left ≫ ν'.φ = 𝟙 _ ≫ (Y'.oF.etaA x).left := fun x =>
    LevelCover.sec_cancel ν' Y'.m0.toSABMap _ _ (by
      rw [hν', Category.id_comp]; exact (Y.m0.etaA x).trans (Y'.m0.etaA x).symm)

  have hr₀ : r₀ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap k := by
    have := RaisedTransition.mono_spMap_of_isDedFrac hβ₁'
    obtain ⟨σ, q₁, q₂⟩ : ∃ σ : Y'.X ⟶ Y₁'.X, σ ≫ Y₁'.s = Y'.s ≫ spMap e ∧ Y'.j ≫ σ = r₀ ≫ Y₁'.j :=
      ⟨a₀.π, a₀.π_over, a₀.j_comm⟩
    have q₃ : Y₁'.j ≫ Y₁'.s = pullback.snd _ _ ≫ spMap β₁' := Cpt.openImmersion_comp_structure_eq_generic (ofModel Y₁')
    have q₄ : Y'.j ≫ Y'.s = pullback.snd _ _ ≫ spMap β' := Cpt.openImmersion_comp_structure_eq_generic (ofModel Y')
    rw [← cancel_mono (spMap β₁'), Category.assoc, ← q₃, ← Category.assoc, ← q₂, Category.assoc, q₁,
      ← Category.assoc, q₄, Category.assoc, Category.assoc, ← spMap_comp, ← spMap_comp, he]
  obtain ⟨νa, hνa⟩ := LevelCover.sab_comp ν Y₁.m0.toSABMap rfl
  obtain ⟨ν₁, hν₁⟩ := LevelCover.sab_comp ν' ν₀ (Category.id_comp r₀)
  obtain ⟨νb, hνb⟩ := LevelCover.sab_comp ν₁ Y₁'.m0.toSABMap rfl
  have hla : LevComp Y.oF Xo₁.univ _ νa := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [hνa, ← Category.assoc, hl.1, Category.assoc, Category.assoc]
      exact congrArg _ (Y₁.m0.eta x)
    · rw [hνa, ← Category.assoc, hl.2, Category.assoc, Category.assoc]
      exact congrArg _ (Y₁.m0.etaA x)
  have hlb : LevComp Y.oF Xo₁.univ _ νb := by
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [hνb, hν₁, ← Category.assoc, ← Category.assoc, LevelCover.sec_pow ν' _ _ (η₁ x), Category.id_comp, hl₀.1,
        Category.assoc, Category.assoc]
      exact congrArg _ (Y₁'.m0.eta x)
    · rw [hνb, hν₁, ← Category.assoc, ← Category.assoc, LevelCover.sec_pow ν' _ _ (η₂ x), Category.id_comp, hl₀.2,
        Category.assoc, Category.assoc]
      exact congrArg _ (Y₁'.m0.etaA x)
  have hred : IsReduced (Xo.XF c) := by
    have := Xo.smooth
    have : Smooth Xo.s := SmoothOfRelativeDimension.smooth D.dim _
    exact (GlobalTheory.isReduced_isNormalScheme_isLocallyNoetherian_of_smooth_over_field c.F _ (pullback.snd _ _)
      inferInstance).1
  obtain ⟨e₁, e₂⟩ := GlobalTheory.LevUniq.map_to_univ_unique L₁ L₂ L₃ E H D l₁ l Xo₁ _ _ _ _ Y.oF _ _ νa νb hred
    (by rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% hr, reassoc_of% hr₀]) hla hlb
  obtain rfl : r = r₀ := pullback.hom_ext e₁ (hr.trans hr₀.symm)

  have hinj : Function.Injective β' := by
    letI := β'.toAlgebra
    have := hβ'.2.2
    exact IsFractionRing.injective V c.F
  have hbb : e.comp b₁ = b.comp b₀ := RingHom.ext fun x => hinj (by
    change (β'.comp e) (b₁ x) = (β'.comp b) (b₀ x)
    rw [he, hb]
    change k ((β₁'.comp b₁) x) = (β.comp b₀) x
    rw [hb₁, hb₀]
    rfl)
  obtain ⟨ρ, mu, hρ, hρj, hρφ⟩ : ∃ (ρ : Y.X ⟶ Y₁.X) (mu : SABMap Y.t Y₁.t ρ), ρ ≫ Y₁.s = Y.s ≫ spMap b₀ ∧
      Y.j ≫ ρ = r ≫ Y₁.j ∧ Y.m.φ ≫ mu.φ = ν.φ ≫ Y₁.m.φ := ⟨A.π, A.mu, A.π_over, A.j_comm, A.φ_comm⟩
  have w₀ : (pullback.fst Y.s (spMap b) ≫ ρ) ≫ Y₁.s = (pullback.snd _ _ ≫ spMap e) ≫ spMap b₁ := by
    rw [Category.assoc, hρ, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc,
      ← spMap_comp, ← spMap_comp, hbb]
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : pullback Y.s (spMap b) ⟶ pullback Y₁.s (spMap b₁),
      g₀ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ ρ := ⟨_, pullback.lift_fst _ _ w₀⟩
  obtain ⟨τ, ⟨n₁⟩⟩ : ∃ τ, Nonempty (SABMap τ Y.t (pullback.fst Y.s (spMap b))) := by
    obtain ⟨_, _, _, _, _, n₁, -⟩ := sabPull Out.CubePf.cubePull (pullback.fst Y.s (spMap b)) Y.t
    exact ⟨_, ⟨n₁⟩⟩
  obtain ⟨k₁, hk₁⟩ := LevelCover.sab_comp n₁ mu rfl
  obtain ⟨k₂, hk₂⟩ := LevelCover.sab_cancel p₁ k₁ g₀ hg₀
  obtain ⟨n₂, hn₂⟩ := LevelCover.sab_comp k₂ p₂ rfl
  have hj₁ : Y₁.j ≫ Y₁.s = pullback.snd _ _ ≫ spMap β₁ := Cpt.openImmersion_comp_structure_eq_generic (ofModel Y₁)
  have w₁ : Y₁.j ≫ Y₁.s = (pullback.snd _ _ ≫ spMap β₁') ≫ spMap b₁ := by
    rw [hj₁, Category.assoc, ← spMap_comp, hb₁]
  refine dominates_of_above Y Y' b (ofModel Y₁') a₀ ν' hν' (g₀ ≫ f₁) _ n₁ n₂ hβ hβ' hb (fun g hg => ?_) fun y hy => ?_
  · have hg₁ : (g ≫ g₀) ≫ pullback.fst _ _ = r ≫ Y₁.j := by
      rw [Category.assoc, hg₀, ← Category.assoc, hg, hρj]
    have : g ≫ g₀ = r ≫ pullback.lift _ _ w₁ := by
      apply pullback.hom_ext
      · rw [hg₁, Category.assoc, pullback.lift_fst]
      · rw [Category.assoc r, pullback.lift_snd, ← Category.assoc r]
        apply eq_of_overring hβ₁ hβ₁' hb₁
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, hg₁, Category.assoc, Category.assoc, hj₁]
    change g ≫ g₀ ≫ f₁ = r ≫ Y₁'.j
    rw [← Category.assoc, this, Category.assoc, hf₁ _ (pullback.lift_fst _ _ _)]
  · have := hφ₁ _ (y ≫ k₂.φ) ν.φ ν₁.φ (by rw [Category.assoc, hk₂, hk₁, ← Category.assoc, hy, hρφ])
      (hνa.symm.trans (e₂.trans hνb)) ((sabMap_w ν).trans (sabMap_w ν₁).symm)
    change y ≫ n₂.φ = ν'.φ ≫ ν₀.φ ≫ Y₁'.m.φ
    rw [hn₂, ← Category.assoc, this, hν₁, Category.assoc]
end GlobalTheory.GlobalAllLevels
