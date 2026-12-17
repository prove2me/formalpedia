-- Prove2me | solution 1 for UpperTheory.algebraic_points_degree_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:53:02.743938+00:00
-- url     : https://prove2.me/submissions/c4e5dfb8-bf71-4738-b6b2-9e3ccbe93337

import Mathlib
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_b1.hex_4d.Def_Development_AutomorphicArithmetic_DivisorFrames_AlgebraicPointsDegreeSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_2d.hex_04.Thm_GlobalTheory_AugCot_map_surjective
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_59.hex_0a.Thm_GlobalTheory_DiscEval_IsDiscPoint_comp_algebraMap
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_7f.hex_5b.Thm_GlobalTheory_FrameCmp_Ind_of_injective
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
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
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_44.hex_c9.Thm_GlobalTheory_ProjVar_CxExt_map_injective
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_2a.hex_96.Thm_GlobalTheory_Twist_SecModule_of_injective
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_ZH_TestVal_charZero
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
section
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad
private theorem embedding_fibre_constant_card {L K : Type} [Field L] [NumberField L] [Field K] [NumberField K] (j : L →+* K) :
    ∃ d : ℕ, 0 < d ∧ d * Module.finrank ℚ L = Module.finrank ℚ K ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : L →+* Ω), Nat.card {θ : K →+* Ω // θ.comp j = ψ} = d := by
  letI : Algebra L K := j.toAlgebra
  haveI : IsScalarTower ℚ L K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  haveI : Module.Finite L K := Module.Finite.of_restrictScalars_finite ℚ L K
  refine ⟨Module.finrank L K, Module.finrank_pos, by rw [mul_comm, Module.finrank_mul_finrank], ?_⟩
  intro Ω _ _ ψ
  letI : Algebra L Ω := ψ.toAlgebra
  have e : {θ : K →+* Ω // θ.comp j = ψ} ≃ (K →ₐ[L] Ω) :=
    ⟨fun θ => ⟨θ.1, fun a => RingHom.congr_fun θ.2 a⟩, fun θ => ⟨θ.toRingHom, θ.comp_algebraMap⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]
private theorem residueField_embedding_points_equiv {F Ω : Type} [Field F] [Field Ω] {X : Scheme.{0}} (s : X ⟶ Sp F) (x : X)
    (ι : CommRingCat.of F ⟶ X.residueField x) (hι : Spec.map ι = X.fromSpecResidueField x ≫ s) (σ : F →+* Ω) :
    ∃ E : {ψ : X.residueField x →+* Ω // ψ.comp ι.hom = σ} ≃
        {z : {z : Sp Ω ⟶ X // z ≫ s = spMap σ} // below z.1 = x},
      ∀ ψ, (E ψ).1.1 = Spec.map (CommRingCat.ofHom ψ.1) ≫ X.fromSpecResidueField x := by
  have hP (ψ : {ψ : X.residueField x →+* Ω // ψ.comp ι.hom = σ}) :
      (Spec.map (CommRingCat.ofHom ψ.1) ≫ X.fromSpecResidueField x) ≫ s = spMap σ := by
    have h : ι ≫ CommRingCat.ofHom ψ.1 = CommRingCat.ofHom σ := CommRingCat.hom_ext ψ.2
    rw [Category.assoc, ← hι, ← Spec.map_comp]
    exact congrArg Spec.map h
  let P : {ψ : X.residueField x →+* Ω // ψ.comp ι.hom = σ} →
      {z : {z : Sp Ω ⟶ X // z ≫ s = spMap σ} // below z.1 = x} :=
    fun ψ => ⟨⟨Spec.map (CommRingCat.ofHom ψ.1) ≫ X.fromSpecResidueField x, hP ψ⟩,
      (Scheme.Hom.comp_apply _ _ _).trans (Scheme.fromSpecResidueField_apply x _)⟩
  refine ⟨Equiv.ofBijective P ⟨fun a b h => ?_, ?_⟩, fun _ => rfl⟩
  · have h1 : Spec.map (CommRingCat.ofHom a.1) ≫ X.fromSpecResidueField x =
        Spec.map (CommRingCat.ofHom b.1) ≫ X.fromSpecResidueField x := congrArg (fun t => t.1.1) h
    exact Subtype.ext (congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono _).1 h1)))
  · rintro ⟨⟨y, hy⟩, hyx⟩
    obtain ⟨ψ, h⟩ : ∃ ψ : X.residueField x ⟶ CommRingCat.of Ω, Spec.map ψ ≫ X.fromSpecResidueField x = y := by
      subst hyx
      exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X y⟩
    have h2 : Spec.map (ι ≫ ψ) = Spec.map (CommRingCat.ofHom σ) := by
      rw [Spec.map_comp, hι, ← Category.assoc, h]
      exact hy
    exact ⟨⟨ψ.hom, congrArg CommRingCat.Hom.hom (Spec.map_injective h2)⟩, Subtype.ext (Subtype.ext h)⟩
private theorem finsum_fibre_degree {F L K Ω : Type} [Field F] [Field L] [NumberField L] [Field K] [NumberField K]
    [Field Ω] [CharZero Ω] (ι : F →+* L) (j : L →+* K) (σ : F →+* Ω) (d : ℕ)
    (hd : ∀ ψ : L →+* Ω, Nat.card {θ : K →+* Ω // θ.comp j = ψ} = d)
    (h : {ψ : L →+* Ω // ψ.comp ι = σ} → ℝ) (G : (K →+* Ω) → ℝ)
    (hG : ∀ (θ : K →+* Ω) (ψ : {ψ : L →+* Ω // ψ.comp ι = σ}), θ.comp j = ψ.1 → h ψ = G θ) :
    (d : ℝ) * ∑ᶠ ψ, h ψ = ∑ᶠ (θ : K →+* Ω) (_ : θ.comp (j.comp ι) = σ), G θ := by
  classical
  rw [← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
  let r : {θ : K →+* Ω // θ.comp (j.comp ι) = σ} → {ψ : L →+* Ω // ψ.comp ι = σ} :=
    fun θ => ⟨θ.1.comp j, θ.2⟩
  rw [← Finset.sum_fiberwise Finset.univ r]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => h ψ) fun θ hθ =>
    (hG θ.1 ψ (congrArg Subtype.val (Finset.mem_filter.1 hθ).2)).symm, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← hd ψ.1, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ⟨fun θ => ⟨⟨θ.1, by rw [← RingHom.comp_assoc, θ.2, ψ.2]⟩, Subtype.ext θ.2⟩,
    fun θ => ⟨θ.1.1, congrArg Subtype.val θ.2⟩, fun _ => rfl, fun _ => rfl⟩
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad
namespace UpperTheory
theorem _root_.solution :
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] (Y : Var F) (φ : F →+* K) (q : Sp K ⟶ Y.X), q ≫ Y.str = spMap φ → ∃ d : ℕ, 0 < d ∧ d * Module.finrank ℚ F * Nat.card {y : AlgPt Y // below y.1 = below q} = Module.finrank ℚ K ∧ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (σ : F →+* Ω) (f : {z : Sp Ω ⟶ Y.X // z ≫ Y.str = spMap σ} → ℝ) (G : (K →+* Ω) → ℝ), (∀ (θ : K →+* Ω) (z : {z : Sp Ω ⟶ Y.X // z ≫ Y.str = spMap σ}), θ.comp φ = σ → z.1 = spMap θ ≫ q → f z = G θ) → (d : ℝ) * ∑ᶠ (z : {z : Sp Ω ⟶ Y.X // z ≫ Y.str = spMap σ}) (_ : below z.1 = below q), f z = ∑ᶠ (θ : K →+* Ω) (_ : θ.comp φ = σ), G θ := by
  intro F K _ _ _ _ Y φ q hq
  obtain ⟨ι, hι⟩ := Spec.map_surjective (Y.X.fromSpecResidueField (below q) ≫ Y.str)
  obtain ⟨j, hj⟩ : ∃ j : Y.X.residueField (below q) ⟶ CommRingCat.of K,
      Spec.map j ≫ Y.X.fromSpecResidueField (below q) = q :=
    ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Y.X q⟩
  have hφ : j.hom.comp ι.hom = φ := by
    have h2 : Spec.map (ι ≫ j) = Spec.map (CommRingCat.ofHom φ) := by
      rw [Spec.map_comp, hι, ← Category.assoc, hj]
      exact hq
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
  haveI : CharZero (Y.X.residueField (below q)) := j.hom.charZero
  haveI : NumberField (Y.X.residueField (below q)) :=
    { to_finiteDimensional := FiniteDimensional.of_injective j.hom.toRatAlgHom.toLinearMap j.hom.injective }
  obtain ⟨d, hd0, hd1, hd⟩ := embedding_fibre_constant_card j.hom
  obtain ⟨n, -, hn1, hn⟩ := embedding_fibre_constant_card (L := F) ι.hom
  refine ⟨d, hd0, ?_, ?_⟩
  · obtain ⟨E, -⟩ := residueField_embedding_points_equiv Y.str (below q) ι hι (algebraMap F (AlgebraicClosure F))
    have h1 : Nat.card {y : AlgPt Y // below y.1 = below q} = n :=
      (Nat.card_congr E).symm.trans (hn _ _)
    rw [h1, ← hd1, ← hn1]
    ring
  · intro Ω _ _ σ f G hfG
    haveI : CharZero Ω := charZero_of_injective_ringHom σ.injective
    obtain ⟨E, hE⟩ := residueField_embedding_points_equiv Y.str (below q) ι hι σ
    have h1 := finsum_fibre_degree (F := F) ι.hom j.hom σ d (hd Ω) (fun ψ => f (E ψ).1) G fun θ ψ hθ => by
      refine hfG θ _ ?_ ?_
      · rw [← hφ, ← RingHom.comp_assoc, hθ, ψ.2]
      · have h3 : CommRingCat.ofHom ψ.1 = j ≫ CommRingCat.ofHom θ := CommRingCat.hom_ext hθ.symm
        rw [hE, h3, Spec.map_comp, Category.assoc, hj]
    rw [hφ] at h1
    rw [← h1, ← finsum_subtype_eq_finsum_cond, ← finsum_comp_equiv E]
end UpperTheory
