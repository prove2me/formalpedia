-- Prove2me | solution 1 for GlobalTheory.T.cm_torsion_mem_closure_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:31:35.587544+00:00
-- url     : https://prove2.me/submissions/8d85ce62-573c-4113-95ee-4c1cf9b82add

import Mathlib
import Definitions.hex_46.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLinearHomProd
import Definitions.hex_6f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsAbelianSchemeOfIsPrincipal
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_13.hex_f8.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsNsmulMemSumImageLatticeOfSurjectiveMod
import Definitions.hex_ca.hex_de.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsInjectiveLatticeHomRingOfIntegersOfFinrank
import Definitions.hex_62.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTorsionMemClosureGenerators
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_AHWeil_dim_eq
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_e4.hex_dc.Thm_GlobalTheory_CompHt_IsHTFrameCp_mem
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_c0.hex_14.Thm_GlobalTheory_HTLat_OmegaRank_Corr_mul
import Theorems.hex_82.hex_83.Thm_GlobalTheory_HTLat_OmegaRank_Corr_one
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_49.hex_60.Thm_GlobalTheory_HodgeTateStep_HasDlog_mul
import Theorems.hex_a8.hex_b5.Thm_GlobalTheory_HomLinear_exists_linear_of_isMonHom
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_d7.hex_ce.Thm_GlobalTheory_PairingLevels_Rep_rigid
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_98.hex_43.Thm_GlobalTheory_RationalPoint_pt_injective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_b0.hex_20.Thm_GlobalTheory_TorusNil_pt_injective
import Theorems.hex_9a.hex_9d.Thm_GlobalTheory_TorusTransfer_tangent_bijective
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bf.hex_98.Thm_GlobalTheory_UU_TorusCompat_isMonHom
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_19.hex_11.Thm_GlobalTheory_powPolOf_A
import Theorems.hex_0e.hex_f7.Thm_GlobalTheory_powPolOf_g
import Theorems.hex_17.hex_d7.Thm_GlobalTheory_powPol_A
import Theorems.hex_86.hex_af.Thm_GlobalTheory_powPol_g
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_13.hex_43.Thm_GlobalTheory_thetaUnifAV_all
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pt_injective
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add
import Theorems.hex_89.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_eB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_6f.hex_d3.Thm_ReciprocityTheory_PGsh_L2_e_zero
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_9c.hex_92.Thm_UpperTheory_exists_injective_lattice_hom_ringOfIntegers_of_finrank_ge
import Theorems.hex_e8.hex_01.Thm_UpperTheory_exists_nsmul_mem_sum_image_lattice_of_surjective_mod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.powPolOf_A
attribute [local simp] GlobalTheory.powPolOf_g
attribute [local simp] GlobalTheory.powPol_A
attribute [local simp] GlobalTheory.powPol_g
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open NumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlatCM.CplxGen
section Points
open scoped CategoryTheory.Obj
variable {S : Scheme.{0}} (f : Sp ℂ ⟶ S)
private theorem pt_injective {G : Over S} : Function.Injective (pt f (G := G)) := fun a b e =>
  Over.OverMorphism.ext (pullback.hom_ext (congrArg (fun q => q.left) e) ((Over.w a).trans (Over.w b).symm))
private theorem pt_surjective {G : Over S} : Function.Surjective (pt f (G := G)) := fun y =>
  ⟨Over.homMk (pullback.lift y.left (𝟙 _) ((Over.w y).trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _),
    Over.OverMorphism.ext (pullback.lift_fst _ _ _)⟩
private theorem pt_map {G G' : Over S} (φ : G ⟶ G') (x : 𝟙_ (Over (Sp ℂ)) ⟶ (Over.pullback f).obj G) :
    pt f (x ≫ (Over.pullback f).map φ) = pt f x ≫ φ := by
  refine Over.OverMorphism.ext ?_
  simp only [pt, Over.homMk_left, Over.comp_left, Over.pullback_map_left, Category.assoc]
  exact congrArg (x.left ≫ ·) (pullback.lift_fst _ _ _)
private theorem pt_mul {G : Over S} [GrpObj G] (x y : 𝟙_ (Over (Sp ℂ)) ⟶ (Over.pullback f).obj G) :
    pt f (x * y) = pt f x * pt f y := by
  let ρ : Over.mk ((𝟙_ (Over (Sp ℂ))).hom ≫ f) ⟶ Over.mk f := Over.homMk (𝟙 _) (by simp)
  have h := (isGrpPullback_pullback G f).2 _ x y (ρ ≫ pt f x) (ρ ≫ pt f y) (Category.id_comp _) (Category.id_comp _)
  rw [← MonObj.comp_mul] at h
  refine Over.OverMorphism.ext ?_
  exact h.symm.trans (Category.id_comp _)
private theorem exists_unif (P : Out.PolAV S) : ∃ (L : LB ((Over.pullback f).obj P.A).left)
    (_ : HolUnif ((Over.pullback f).obj P.A) L P.g), IsAbelianScheme ((Over.pullback f).obj P.A) ∧
      SmoothOfRelativeDimension P.g ((Over.pullback f).obj P.A).hom := by
  have := P.isAb.comm
  let Q := TorsionTauCompare.polOfPullback P _ (isGrpPullback_pullback P.A f)
  obtain ⟨rig, hrig⟩ := Q.rigid
  obtain ⟨v, -⟩ := thetaUnifAV_all Q rig hrig
  exact ⟨_, v, Q.isAb, Q.smoothDim⟩
private theorem exists_unif_points (P Q : Out.PolAV S) :
    ∃ (ΛA : Submodule ℤ (Fin P.g → ℂ)) (ΛB : Submodule ℤ (Fin Q.g → ℂ))
      (eA : (Fin P.g → ℂ) → (Over.mk f ⟶ P.A)) (eB : (Fin Q.g → ℂ) → (Over.mk f ⟶ Q.A)),
      (∀ z w, eA (z + w) = eA z * eA w) ∧ Function.Surjective eA ∧ (∀ z, eA z = 1 ↔ z ∈ ΛA) ∧
      DiscreteTopology ΛA ∧ Submodule.span ℝ (ΛA : Set (Fin P.g → ℂ)) = ⊤ ∧
      (∀ z w, eB (z + w) = eB z * eB w) ∧ Function.Surjective eB ∧ (∀ z, eB z = 1 ↔ z ∈ ΛB) ∧
      DiscreteTopology ΛB ∧
      (∀ φ : P.A ⟶ P.A, IsMonHom φ → ∃ M : (Fin P.g → ℂ) →ₗ[ℂ] (Fin P.g → ℂ), ∀ z, eA (M z) = eA z ≫ φ) ∧
      (∀ φ : Q.A ⟶ Q.A, IsMonHom φ → ∃ M : (Fin Q.g → ℂ) →ₗ[ℂ] (Fin Q.g → ℂ), ∀ z, eB (M z) = eB z ≫ φ) ∧
      (∀ φ : P.A ⟶ Q.A, IsMonHom φ → ∃ M : (Fin P.g → ℂ) →ₗ[ℂ] (Fin Q.g → ℂ), ∀ z, eB (M z) = eA z ≫ φ) := by
  obtain ⟨L, u, hA, hdA⟩ := exists_unif f P
  obtain ⟨L', v, hB, hdB⟩ := exists_unif f Q
  have hu := TorusTransfer.tangent_bijective u hdA
  have hv := TorusTransfer.tangent_bijective v hdB
  have one : ∀ {G : Over S} [GrpObj G] (x : 𝟙_ (Over (Sp ℂ)) ⟶ (Over.pullback f).obj G), pt f x = 1 ↔ x = 1 :=
    fun {G} _ x => map_eq_one_iff (MonoidHom.mk' (pt f (G := G)) (pt_mul f)) (pt_injective f)
  refine ⟨u.Λ, v.Λ, fun z => pt f (u.ex z), fun z => pt f (v.ex z),
    fun z w => by beta_reduce; rw [u.ex_add, pt_mul],
    (pt_surjective f).comp u.ex_onto, fun z => (one _).trans (u.ker z), u.discrete, u.full,
    fun z w => by beta_reduce; rw [v.ex_add, pt_mul], (pt_surjective f).comp v.ex_onto, fun z => (one _).trans (v.ker z),
    v.discrete, fun φ _ => ?_, fun φ _ => ?_, fun φ _ => ?_⟩
  · obtain ⟨M, hM, -⟩ := HomLinear.exists_linear_of_isMonHom _ _ hA hA _ _ _ _ u u hu.1 hu.2
      ((Over.pullback f).map φ) inferInstance
    exact ⟨M, fun z => by beta_reduce; rw [hM, pt_map]⟩
  · obtain ⟨M, hM, -⟩ := HomLinear.exists_linear_of_isMonHom _ _ hB hB _ _ _ _ v v hv.1 hv.2
      ((Over.pullback f).map φ) inferInstance
    exact ⟨M, fun z => by beta_reduce; rw [hM, pt_map]⟩
  · obtain ⟨M, hM, -⟩ := HomLinear.exists_linear_of_isMonHom _ _ hA hB _ _ _ _ u v hv.1 hv.2
      ((Over.pullback f).map φ) inferInstance
    exact ⟨M, fun z => by beta_reduce; rw [hM, pt_map]⟩
end Points
private theorem lattice_mem_closure (E : Type) [Field E] [NumberField E] (gA gB p : ℕ)
    (ΛA : Submodule ℤ (Fin gA → ℂ)) (ΛB : Submodule ℤ (Fin gB → ℂ)) (αA : 𝓞 E →+* Module.End ℂ (Fin gA → ℂ))
    (αB : 𝓞 E →+* Module.End ℂ (Fin gB → ℂ)) (J : Fin p → (Fin gA → ℂ) →ₗ[ℂ] (Fin gB → ℂ))
    (hdim : 2 * gA ≤ Module.finrank ℚ E) (hAd : DiscreteTopology ΛA)
    (hAf : Submodule.span ℝ (ΛA : Set (Fin gA → ℂ)) = ⊤) (hBd : DiscreteTopology ΛB)
    (sA : ∀ s, ∀ z ∈ ΛA, αA s z ∈ ΛA) (sB : ∀ s, ∀ z ∈ ΛB, αB s z ∈ ΛB)
    (inter : ∀ a s z, J a (αA s z) = αB s (J a z)) (hJ : ∀ a, ∀ z ∈ ΛA, J a z ∈ ΛB)
    (honto : ∀ w, ∃ v : Fin p → (Fin gA → ℂ), w - ∑ a, J a (v a) ∈ ΛB) (l : Fin gB → ℂ) (hl : l ∈ ΛB) :
    l ∈ AddSubmonoid.closure {w : Fin gB → ℂ | ∃ (m : ℕ) (z : Fin p → 𝓞 E) (x : Fin gA → ℂ), 0 < m ∧ x ∈ ΛA ∧
      (∀ x' ∈ ΛA, (m : ℂ)⁻¹ • ∑ a, J a (αA (z a) x') ∈ ΛB) ∧ w = (m : ℂ)⁻¹ • ∑ a, J a (αA (z a) x)} := by
  classical
  obtain ⟨N, x, hN, hx, hNl⟩ := UpperTheory.exists_nsmul_mem_sum_image_lattice_of_surjective_mod gA gB p ΛA ΛB J hAf hBd hJ honto l hl
  obtain ⟨j, hj, hjs⟩ := UpperTheory.exists_injective_lattice_hom_ringOfIntegers_of_finrank_ge E gA ΛA αA hdim hAd sA
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  let I : Ideal (𝓞 E) := Ideal.span (Set.range j)
  by_cases hI : I = ⊥
  · have h0 : ∀ a, x a = 0 := fun a => by
      have h : j ⟨x a, hx a⟩ ∈ I := Ideal.subset_span ⟨_, rfl⟩
      rw [hI, Ideal.mem_bot, ← map_zero j] at h
      exact congrArg Subtype.val (hj h)
    simp only [h0, map_zero, Finset.sum_const_zero] at hNl
    rw [(smul_eq_zero.1 hNl).resolve_left hN.ne']
    exact zero_mem _
  obtain ⟨c, hcI, hc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨I', hI'⟩ : I ∣ Ideal.span {c} := Ideal.dvd_span_singleton.2 hcI
  have hmem : ∀ t ∈ I, ∃ y : ΛA, j y = t := fun t ht => by
    refine Submodule.span_induction (p := fun t _ => ∃ y : ΛA, j y = t) (fun t ht => ht) ⟨0, map_zero _⟩ ?_ ?_ ht
    · rintro _ _ - - ⟨y, rfl⟩ ⟨y', rfl⟩
      exact ⟨y + y', map_add _ _ _⟩
    · rintro s _ - ⟨y, rfl⟩
      exact ⟨_, hjs s y⟩
  have hdiv : ∀ b ∈ I', ∀ y : ΛA, ∃ u, u * c = j y * b := fun b hb y =>
    Ideal.mem_span_singleton'.1 (hI' ▸ Ideal.mul_mem_mul (Ideal.subset_span ⟨y, rfl⟩) hb)
  have key : ∀ t ∈ I * I', ∃ u, u * c = t ∧ αB u l ∈ AddSubmonoid.closure
      {w : Fin gB → ℂ | ∃ (m : ℕ) (z : Fin p → 𝓞 E) (x : Fin gA → ℂ), 0 < m ∧ x ∈ ΛA ∧
        (∀ x' ∈ ΛA, (m : ℂ)⁻¹ • ∑ a, J a (αA (z a) x') ∈ ΛB) ∧ w = (m : ℂ)⁻¹ • ∑ a, J a (αA (z a) x)} := by
    intro t ht
    refine Submodule.mul_induction_on ht (fun r hr b hb => ?_) ?_
    · obtain ⟨y, rfl⟩ := hmem r hr
      choose φ hφ using hdiv b hb
      have hsw : ∀ y y' : ΛA, αA (φ y) y' = αA (φ y') y := fun y y' => by
        have h : (⟨αA (φ y) y', sA _ _ y'.2⟩ : ΛA) = ⟨αA (φ y') y, sA _ _ y.2⟩ := hj (by
          rw [hjs, hjs]
          refine mul_right_cancel₀ hc ?_
          linear_combination j y' * hφ y - j y * hφ y')
        exact congrArg Subtype.val h
      have hval : ∀ y' : ΛA, (N : ℂ)⁻¹ • ∑ a, J a (αA (φ ⟨x a, hx a⟩) y') = αB (φ y') l := fun y' => by
        have : ∑ a, J a (αA (φ ⟨x a, hx a⟩) y') = N • αB (φ y') l := by
          rw [← map_nsmul, hNl, map_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [hsw, inter]
        rw [this, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hN0, one_smul]
      refine ⟨φ y, hφ y, AddSubmonoid.subset_closure ⟨N, fun a => φ ⟨x a, hx a⟩, y, hN, y.2, fun x' hx' => ?_,
        (hval y).symm⟩⟩
      rw [hval ⟨x', hx'⟩]
      exact sB _ _ hl
    · rintro _ _ ⟨u, rfl, hu⟩ ⟨u', rfl, hu'⟩
      exact ⟨u + u', add_mul _ _ _, by rw [map_add, LinearMap.add_apply]; exact add_mem hu hu'⟩
  obtain ⟨u, hu, h⟩ := key c (hI' ▸ Ideal.mem_span_singleton_self c)
  obtain rfl : u = 1 := mul_right_cancel₀ hc (hu.trans (_root_.one_mul c).symm)
  simpa using h
section Unif
variable {P : Type} [CommGroup P] {g : ℕ} {e : (Fin g → ℂ) → P} {Λ : Submodule ℤ (Fin g → ℂ)}
private theorem eq_zero_of_smul_mem (hd : DiscreteTopology Λ) {z : Fin g → ℂ} (hz : ∀ t : ℂ, t • z ∈ Λ) : z = 0 := by
  have hc : Continuous fun t : ℂ => (⟨t • z, hz t⟩ : Λ) := by fun_prop
  have h := (IsLocallyConstant.iff_continuous _).2 hc |>.apply_eq_of_preconnectedSpace 1 0
  simpa using congrArg Subtype.val h
private theorem e_sub (hadd : ∀ z w, e (z + w) = e z * e w) (z w : Fin g → ℂ) : e (z - w) = e z * (e w)⁻¹ := by
  have h := hadd (z - w) w
  rw [sub_add_cancel] at h
  rw [h, mul_inv_cancel_right]
private theorem e_nsmul (hadd : ∀ z w, e (z + w) = e z * e w) (k : ℕ) (z : Fin g → ℂ) : e (k • z) = e z ^ k :=
  congrArg Additive.toMul (map_nsmul (eHom hadd) k z)
private theorem e_sum (hadd : ∀ z w, e (z + w) = e z * e w) {Idx : Type} (s : Finset Idx) (f : Idx → Fin g → ℂ) :
    e (s.sum f) = s.prod (fun i => e (f i)) :=
  congrArg Additive.toMul (map_sum (eHom hadd) f s)
private theorem mem_of_eq (hadd : ∀ z w, e (z + w) = e z * e w) (hker : ∀ z, e z = 1 ↔ z ∈ Λ) {z w : Fin g → ℂ}
    (h : e z = e w) : z - w ∈ Λ := by
  rw [← hker, e_sub hadd, h, mul_inv_cancel]
private theorem rigid (hadd : ∀ z w, e (z + w) = e z * e w) (hker : ∀ z, e z = 1 ↔ z ∈ Λ) (hd : DiscreteTopology Λ)
    {W : Type} [AddCommGroup W] [Module ℂ W] (M M' : W →ₗ[ℂ] (Fin g → ℂ)) (h : ∀ z, e (M z) = e (M' z)) :
    M = M' := by
  ext1 z
  have := eq_zero_of_smul_mem hd (z := M z - M' z) fun t => by
    have := mem_of_eq hadd hker (h (t • z))
    rwa [map_smul, map_smul, ← smul_sub] at this
  exact sub_eq_zero.1 this
end Unif
private theorem comp_prod' {S : Scheme.{0}} {T A B : Over S} [MonObj B] [IsCommMonObj B] {Idx : Type} (s : Finset Idx)
    (x : T ⟶ A) (f : Idx → (A ⟶ B)) : x ≫ s.prod f = s.prod (fun i => x ≫ f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, MonObj.comp_mul, ih]
private theorem exists_widePullback_of_iteratedLine {P : Type} [CommGroup P] {p : ℕ} (f : Fin p ⊕ Fin 0 → P) (g : Fin p → P)
    (h : ∀ a, g a = f (Sum.inl a)) :
    (List.ofFn fun j : Fin (p + 0) => f (finSumFinEquiv.symm j)).prod * (∏ a, g a)⁻¹ = 1 := by
  rw [List.prod_ofFn, Equiv.prod_comp finSumFinEquiv.symm f, Fintype.prod_sum_type, mul_inv_eq_one]
  simp [h]
end GlobalTheory.FlatCM.CplxGen
end
end

set_option autoImplicit false
open NumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CM
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.CplxGen
namespace GlobalTheory.FlatCM.CplxGen
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E),
    GlobalTheory.IndefiniteRowSideFullHecke.EigenvectorLieDegree.IsHostField H → ∀ (K : Type) [Field K] [NumberField K] (ρ : 𝓞 K) (σ₁ : K →+* ℂ) (p : ℕ)
    (X : GlobalTheory.CM.CMObj H K ρ σ₁ p 0) (n : ℕ), 0 < n →
    ∀ y : Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ X.B.t.G, y ^ n = 1 →
    y ∈ Submonoid.closure {w : Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ X.B.t.G |
      ∃ (m : ℕ) (x : Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ (X.A true).t.G) (z : Fin p → 𝓞 E),
        0 < m ∧ x ^ (n * m) = 1 ∧
        (∀ x' : Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ (X.A true).t.G, x' ^ m = 1 →
          x' ≫ ∏ a, ((X.A true).t.act.act (z a) ≫ GlobalTheory.FlatCM.phiP X a) = 1) ∧
        w = x ≫ ∏ a, ((X.A true).t.act.act (z a) ≫ GlobalTheory.FlatCM.phiP X a)} := by
  intro E _ _ _ H _ K _ _ ρ σ₁ p X n hn y hy
  classical
  obtain ⟨ΛA, ΛB, eA, eB, hAadd, hAsurj, hAker, hAd, hAf, hBadd, hBsurj, hBker, hBd, lA, lB, lJ⟩ :=
    exists_unif_points (spMap (σ₁.comp (algebraMap (𝓞 K) K))) (X.A true).pol X.B.pol
  choose αA hαA using fun s => lA ((X.A true).t.act.act s) ((X.A true).t.act.hom s)
  choose αB hαB using fun s => lB (X.B.t.act.act s) (X.B.t.act.hom s)
  choose J hJ using fun a : Fin p => lJ (GlobalTheory.FlatCM.phiP X a) (X.lin (Sum.inl a)).isMonHom
  have hdim : 2 * (X.A true).g ≤ Module.finrank ℚ E := by
    rw [GlobalTheory.CMSharedCompare.dim_eq (X.A true) X.split X.typeP X.ρ_sq]
    omega
  have act0 : ∀ {G : Over (Sp (𝓞 K))} [GrpObj G] (a : OAct (𝓞 E) G), a.act 0 = 1 := by
    intro G _ a
    have h := a.add 0 0
    rw [add_zero] at h
    simpa using h.symm

  let αA' : 𝓞 E →+* Module.End ℂ (Fin (X.A true).g → ℂ) :=
    { toFun := αA
      map_one' := rigid hAadd hAker hAd _ _ fun z => by
        rw [hαA, (X.A true).t.act.one, Category.comp_id]; rfl
      map_mul' := fun s t => rigid hAadd hAker hAd _ _ fun z => by
        show eA (αA (s * t) z) = eA (αA s (αA t z))
        rw [hαA, hαA, hαA, Category.assoc, ← (X.A true).t.act.mul, mul_comm]
      map_zero' := rigid hAadd hAker hAd _ _ fun z => by
        show eA (αA 0 z) = eA 0
        rw [hαA, act0, MonObj.comp_one, e_zero hAadd]
      map_add' := fun s t => rigid hAadd hAker hAd _ _ fun z => by
        show eA (αA (s + t) z) = eA (αA s z + αA t z)
        rw [hαA, hAadd, hαA, hαA, (X.A true).t.act.add, MonObj.comp_mul] }
  let αB' : 𝓞 E →+* Module.End ℂ (Fin X.B.g → ℂ) :=
    { toFun := αB
      map_one' := rigid hBadd hBker hBd _ _ fun z => by
        rw [hαB, X.B.t.act.one, Category.comp_id]; rfl
      map_mul' := fun s t => rigid hBadd hBker hBd _ _ fun z => by
        show eB (αB (s * t) z) = eB (αB s (αB t z))
        rw [hαB, hαB, hαB, Category.assoc, ← X.B.t.act.mul, mul_comm]
      map_zero' := rigid hBadd hBker hBd _ _ fun z => by
        show eB (αB 0 z) = eB 0
        rw [hαB, act0, MonObj.comp_one, e_zero hBadd]
      map_add' := fun s t => rigid hBadd hBker hBd _ _ fun z => by
        show eB (αB (s + t) z) = eB (αB s z + αB t z)
        rw [hαB, hBadd, hαB, hαB, X.B.t.act.add, MonObj.comp_mul] }
  have lin : ∀ a, Serre.IsLinearHom (X.A true).t.act X.B.t.act (GlobalTheory.FlatCM.phiP X a) := fun a => X.lin (Sum.inl a)
  have stabA : ∀ s, ∀ z ∈ ΛA, αA' s z ∈ ΛA := fun s z hz => by
    have := (X.A true).t.act.hom s
    rw [← hAker] at hz ⊢
    show eA (αA s z) = 1
    rw [hαA, hz, MonObj.one_comp]
  have stabB : ∀ s, ∀ z ∈ ΛB, αB' s z ∈ ΛB := fun s z hz => by
    have := X.B.t.act.hom s
    rw [← hBker] at hz ⊢
    show eB (αB s z) = 1
    rw [hαB, hz, MonObj.one_comp]
  have inter : ∀ a s z, J a (αA' s z) = αB' s (J a z) := fun a s z => by
    have h := rigid hBadd hBker hBd ((J a).comp (αA s)) ((αB s).comp (J a)) fun z => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hJ, hαA, hαB, hJ, Category.assoc, (lin a).comm,
        Category.assoc]
    exact congrArg (fun M : (Fin (X.A true).g → ℂ) →ₗ[ℂ] (Fin X.B.g → ℂ) => M z) h
  have hJΛ : ∀ a, ∀ z ∈ ΛA, J a z ∈ ΛB := fun a z hz => by
    have := (lin a).isMonHom
    rw [← hAker] at hz
    rw [← hBker, hJ, hz, MonObj.one_comp]
  have honto : ∀ w, ∃ v : Fin p → (Fin (X.A true).g → ℂ), w - ∑ a, J a (v a) ∈ ΛB := by
    intro w
    obtain ⟨x, hx⟩ := X.onto (eB w)
    choose v hv using fun a : Fin p => hAsurj (x (Sum.inl a))
    refine ⟨v, (hBker _).1 ?_⟩
    rw [e_sub hBadd, e_sum hBadd, hx]
    exact exists_widePullback_of_iteratedLine (fun j : Fin p ⊕ Fin 0 => (x j ≫ X.φ j :
      Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ X.B.t.G)) (fun a => eB (J a (v a)))
      fun a => (hJ a (v a)).trans (congrArg (· ≫ GlobalTheory.FlatCM.phiP X a) (hv a))
  have hG : ∀ (u : Fin (X.A true).g → ℂ) (z : Fin p → 𝓞 E),
      eA u ≫ ∏ a, ((X.A true).t.act.act (z a) ≫ GlobalTheory.FlatCM.phiP X a) = eB (∑ a, J a (αA' (z a) u)) := by
    intro u z
    rw [comp_prod', e_sum hBadd]
    refine Finset.prod_congr rfl fun a _ => ?_
    show _ = eB (J a (αA (z a) u))
    rw [hJ, hαA, Category.assoc]
  obtain ⟨w, rfl⟩ := hBsurj y
  have hnw : n • w ∈ ΛB := (hBker _).1 (by rw [e_nsmul hBadd, hy])
  have hcl := lattice_mem_closure E (X.A true).g X.B.g p ΛA ΛB αA' αB' J hdim hAd hAf hBd
    stabA stabB inter hJΛ honto _ hnw
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have key : ∀ l ∈ AddSubmonoid.closure {w : Fin X.B.g → ℂ | ∃ (m : ℕ) (z : Fin p → 𝓞 E) (x : Fin (X.A true).g → ℂ),
      0 < m ∧ x ∈ ΛA ∧ (∀ x' ∈ ΛA, (m : ℂ)⁻¹ • ∑ a, J a (αA' (z a) x') ∈ ΛB) ∧
        w = (m : ℂ)⁻¹ • ∑ a, J a (αA' (z a) x)},
      eB ((n : ℂ)⁻¹ • l) ∈ Submonoid.closure {w : Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ X.B.t.G |
        ∃ (m : ℕ) (x : Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ (X.A true).t.G) (z : Fin p → 𝓞 E),
          0 < m ∧ x ^ (n * m) = 1 ∧
          (∀ x' : Over.mk (spMap (σ₁.comp (algebraMap (𝓞 K) K))) ⟶ (X.A true).t.G, x' ^ m = 1 →
            x' ≫ ∏ a, ((X.A true).t.act.act (z a) ≫ GlobalTheory.FlatCM.phiP X a) = 1) ∧
          w = x ≫ ∏ a, ((X.A true).t.act.act (z a) ≫ GlobalTheory.FlatCM.phiP X a)} := by
    intro l hl
    induction hl using AddSubmonoid.closure_induction with
    | mem t ht =>
      obtain ⟨m, z, x, hm, hx, hkill, rfl⟩ := ht
      have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      refine Submonoid.subset_closure ⟨m, eA (((n * m : ℕ) : ℂ)⁻¹ • x), z, hm, ?_, ?_, ?_⟩
      · rw [← e_nsmul hAadd, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
          mul_inv_cancel₀ (by exact_mod_cast (Nat.mul_pos hn hm).ne'), one_smul]
        exact (hAker x).2 hx
      · intro x' hx'
        obtain ⟨u, rfl⟩ := hAsurj x'
        have hu : m • u ∈ ΛA := (hAker _).1 (by rw [e_nsmul hAadd, hx'])
        have h := hkill _ hu
        have e1 : (m : ℂ)⁻¹ • ∑ a, J a (αA' (z a) (m • u)) = ∑ a, J a (αA' (z a) u) := by
          simp only [map_nsmul, ← Finset.smul_sum]
          rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hm0, one_smul]
        rw [e1] at h
        rw [hG, (hBker _).2 h]
      · rw [hG]
        congr 1
        simp only [map_smul, ← Finset.smul_sum, smul_smul, Nat.cast_mul, mul_inv]
    | zero => rw [smul_zero, e_zero hBadd]; exact Submonoid.one_mem _
    | add a b _ _ ha hb => rw [smul_add, hBadd]; exact Submonoid.mul_mem _ ha hb
  have := key _ hcl
  rwa [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hn0, one_smul] at this
end _root_.GlobalTheory.T
end GlobalTheory.FlatCM.CplxGen
