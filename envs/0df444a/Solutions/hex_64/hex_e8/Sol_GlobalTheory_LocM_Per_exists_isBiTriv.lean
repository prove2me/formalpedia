-- Prove2me | solution 1 for GlobalTheory.LocM.Per.exists_isBiTriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:11:47.665721+00:00
-- url     : https://prove2.me/submissions/a4d76607-fc07-4cc8-8d18-410a0065db61

import Mathlib
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
import Definitions.hex_63.hex_52.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_KerMemAbLocus
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5e.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsUnitOfNorm
import Theorems.hex_84.hex_a3.Thm_GlobalTheory_LocM_Per_psiCoord_iff
import Theorems.hex_d9.hex_7c.Thm_GlobalTheory_LocM_Per_Rel_mul
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_LocM_Per_Rel_congr
import Theorems.hex_cf.hex_75.Thm_GlobalTheory_LocM_Per_Rel_unique
import Theorems.hex_ae.hex_8e.Thm_GlobalTheory_LocM_Per_toStk_valR
import Theorems.hex_e8.hex_18.Thm_GlobalTheory_LocM_Per_isUnit_toStk
import Theorems.hex_a4.hex_61.Thm_GlobalTheory_LocM_Per_corr_of_val_gen
import Theorems.hex_0d.hex_c9.Thm_GlobalTheory_LocM_Per_exists_gen_of_top
import Theorems.hex_4d.hex_49.Thm_GlobalTheory_LocM_Per_cT_left
import Theorems.hex_ae.hex_7b.Thm_GlobalTheory_LocM_Per_xK_eq
import Theorems.hex_9b.hex_0e.Thm_GlobalTheory_LocM_Per_zero_left
import Theorems.hex_9f.hex_19.Thm_GlobalTheory_LocM_Per_rel_psi
import Theorems.hex_64.hex_89.Thm_GlobalTheory_LocM_Per_rigV_val
import Theorems.hex_d0.hex_47.Thm_GlobalTheory_LocM_Per_isUnit_rigAt
import Theorems.hex_02.hex_ee.Thm_GlobalTheory_LocM_Per_rigV_trans
import Theorems.hex_3b.hex_41.Thm_GlobalTheory_LocM_Per_exists_goodK
import Theorems.hex_ff.hex_d1.Thm_GlobalTheory_LocM_Per_rel_val
import Theorems.hex_40.hex_ca.Thm_GlobalTheory_LocM_Per_exists_unit_of_norm
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_68.hex_90.Thm_GlobalTheory_BetaAdd_norm_unit
import Theorems.hex_bd.hex_e1.Thm_GlobalTheory_BetaAdd_over_sec
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_ConstTan_fst_dualMapR
import Theorems.hex_cc.hex_d6.Thm_GlobalTheory_ConstTan_fst_jet
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_ConstTan_snd_dualMapR
import Theorems.hex_a2.hex_36.Thm_GlobalTheory_ConstTan_snd_jet
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_bf.hex_08.Thm_GlobalTheory_DatUniq_norm_unit
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_98.hex_88.Thm_GlobalTheory_EtaVal_Fib_SecTie_unique
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_7e.hex_ab.Thm_GlobalTheory_IotaInj_val_tau
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_e7.hex_a9.Thm_GlobalTheory_PeriodBalance_norm_unit
import Theorems.hex_77.hex_41.Thm_GlobalTheory_PeriodBalance_val_tau
import Theorems.hex_69.hex_f3.Thm_GlobalTheory_PeriodLaws_isFractionRing_intO
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_QBox_SV_unique
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_2e.hex_b8.Thm_GlobalTheory_SymmetricSemicharacter_exists_chart
import Theorems.hex_fd.hex_5b.Thm_GlobalTheory_TauPull_val_tau
import Theorems.hex_3e.hex_c6.Thm_GlobalTheory_TauValues_val_tau
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_UU_RedOnto_Coords_unique
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_03.hex_86.Thm_GlobalTheory_gaussAddValFrac_algebraMap
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_19.hex_ad.Thm_ReciprocityTheory_ChartRestriction_G_DVR_eq_top_of_closedPoint_mem
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_30.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_pt2
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
attribute [local simp] GlobalTheory.ConstTan.fst_dualMapR
attribute [local simp] GlobalTheory.ConstTan.fst_jet
attribute [local simp] GlobalTheory.ConstTan.snd_dualMapR
attribute [local simp] GlobalTheory.ConstTan.snd_jet
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.gaussAddValFrac_algebraMap
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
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



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open Formalism.MainNotions.DIV.Cons (SCF intO)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Per
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {D : DegPre R}
  {C : Type} [NormedField C] [IsUltrametricDist C]
namespace GlobalTheory.LocM.Per
theorem _root_.solution {O : Type} [Ring O] [StarRing O] [Module O D.X] (oa : D.OAct O) (hD : D.TauBimult)
    (g : R →+* intO C) (hex : ∀ χ, ∃ r, PsiCoord D χ r) (hne : ∀ χ r, PsiCoord D χ r → g r ≠ 0)
    (t : D.X → D.X → Cˣ) (hs : ∀ a b, t a b = t b a) (hm : ∀ a a' b, t (a + a') b = t a b * t a' b)
    (hb : ∀ (x : O) a b, t (x • a) b = t a (star x • b))
    (hn : ∀ a b r₁ r₂ r₃, PsiCoord D (a + b) r₁ → PsiCoord D a r₂ → PsiCoord D b r₃ →
      ‖(g r₁ : C)‖ = ‖(t a b : C)‖ * ‖(g r₂ : C)‖ * ‖(g r₃ : C)‖) :
    ∃ e : ∀ a b, BiGen D (Over.mk (spMap g)) a b, IsBiTriv oa e ∧ ∀ a b, IsTauVal g (e a b) (t a b) := by
  have hL := D.P.isLB
  have key : ∀ N t a b r : C, t ≠ 0 → a ≠ 0 → b ≠ 0 → r ≠ 0 → N / (t * a * b * r) * t * a * b * r = N := by
    intros; field_simp
  have gkey : ∀ A B B' Z w k y y' r x : ((Sp (intO C)).presheaf.stalk (gen (intO C)))ˣ, w * k * y * y' * r = x →
      A ^ (-1 : ℤ) * B ^ (1 : ℤ) * B' ^ (1 : ℤ) * Z ^ (-1 : ℤ) * w * k =
        A⁻¹ * x * (B⁻¹ * y)⁻¹ * (B'⁻¹ * y')⁻¹ * (Z * r)⁻¹ := by
    rintro A B B' Z w k y y' r _ rfl
    apply Additive.ofMul.injective
    simp only [zpow_neg, zpow_one, ofMul_mul, ofMul_inv]
    abel
  have := PeriodLaws.isFractionRing_intO (C := C)
  let κ : C →+* (Sp (intO C)).presheaf.stalk (gen (intO C)) := IsLocalization.lift (M := nonZeroDivisors (intO C))
    (g := toStk (intO C)) fun y => isUnit_toStk (nonZeroDivisors.ne_zero y.2)
  have hκ : ∀ v : intO C, κ v = toStk _ v := fun v => IsLocalization.lift_eq _ v
  let k : Cˣ →* _ := Units.map κ.toMonoidHom
  choose r₀ hr₀ using hex
  choose i₀ hi₀ using fun χ => (psiCoord_iff χ _).1 (hr₀ χ)
  obtain ⟨i, hi⟩ := exists_chart hL (eSec D.P.A (closedPoint R))
  have hi : ⊤ ≤ eSec D.P.A ⁻¹ᵁ D.P.L.U i := (DVR.eq_top_of_closedPoint_mem _ hi).ge
  have hC : ∀ χ, (g (r₀ χ) : C) ≠ 0 := fun χ e => hne χ _ (hr₀ χ) (Subtype.ext e)
  have hρ : ‖(g (rigAt D i) : C)‖ = 1 := by
    obtain ⟨u, hu⟩ := isUnit_rigAt hi
    rw [← hu]
    exact BetaAdd.norm_unit ((intO C).subtype.comp g) (fun a => (g a).2) u
  have hρ0 : (g (rigAt D i) : C) ≠ 0 := fun e => by simp [e] at hρ
  choose u hu using fun a b => exists_unit_of_norm
    (x := (g (r₀ (a + b)) : C) / (t a b * g (r₀ a) * g (r₀ b) * g (rigAt D i))) (by
      rw [norm_div, hn a b _ _ _ (hr₀ _) (hr₀ _) (hr₀ _), norm_mul, norm_mul, norm_mul, hρ, _root_.mul_one]
      exact div_self (by simp [hC]))
  let y : D.X → _ := fun χ => k (Units.mk0 _ (hC χ))
  have hy : ∀ χ, (y χ).val = toStk _ (g (r₀ χ)) := fun χ => hκ _
  have htop : ∀ a b, ⊤ ≤ LB.wchart D.P.L (biφ D (Over.mk (spMap g)) a b) ![i₀ (a + b), i₀ a, i₀ b, i] :=
    fun a b z _ => Set.mem_iInter.2 fun n => by
      fin_cases n
      · exact (congrArg (fun q => q z ∈ D.P.L.U _) (cT_left (a + b))).mpr ((hi₀ _).1 trivial)
      · exact (congrArg (fun q => q z ∈ D.P.L.U _) (cT_left a)).mpr ((hi₀ _).1 trivial)
      · exact (congrArg (fun q => q z ∈ D.P.L.U _) (cT_left b)).mpr ((hi₀ _).1 trivial)
      · exact (congrArg (fun q => q z ∈ D.P.L.U _) (zero_left (D := D) (g := g))).mpr (hi trivial)
  choose e he hev using fun a b => exists_gen_of_top hL _ Oinvε _ (htop a b) (unitOn (u a b))
  let Ψ := fun χ j => (trV D (spMap g ≫ (D.c χ).left) j (i₀ χ))⁻¹ * y χ
  have E : ∀ a b j, gen (intO C) ∈ LB.wchart D.P.L (biφ D (Over.mk (spMap g)) a b) j →
      gm (𝟙 (Sp (intO C))) (gen _) (LB.wchart D.P.L (biφ D (Over.mk (spMap g)) a b) j) ((e a b).s j) * k (t a b) =
        Ψ (a + b) (j 0) * (Ψ a (j 1))⁻¹ * (Ψ b (j 2))⁻¹ * (rigV D g (j 3))⁻¹ := by
    intro a b j hj
    have h3 : eSec D.P.A (spMap g (gen _)) ∈ D.P.L.U (j 3) :=
      (congrArg (fun q => q (gen _) ∈ D.P.L.U _) (zero_left (D := D) (g := g))).mp (Set.mem_iInter.1 hj 3)
    have h1 : gm (𝟙 (Sp (intO C))) (gen _) ⊤ (unitOn (u a b)) * k (t a b) * y a * y b * rigV D g i = y (a + b) := by
      apply Units.ext
      have h2 : (gm (𝟙 (Sp (intO C))) (gen _) ⊤ (unitOn (u a b))).val = toStk (intO C) (u a b : intO C) := gm_val _ _ ⊤ trivial _
      simp only [Units.val_mul, hy, rigV_val hi, h2, ← hκ]
      change κ _ * κ (t a b) * _ * _ * _ = _
      simp only [← map_mul]
      rw [hu]
      refine congrArg κ ?_
      exact key _ _ _ _ _ (t a b).ne_zero (hC a) (hC b) hρ0
    refine (congrArg (· * k (t a b)) (hev a b (gen _) j hj)).trans ?_
    have e0 : trF (L := D.P.L) (biφ D (Over.mk (spMap g)) a b) Oinvε (𝟙 (Sp (intO C))) (gen _) j
        ![i₀ (a + b), i₀ a, i₀ b, i] = trV D (spMap g ≫ (D.c (a + b)).left) (j 0) (i₀ (a + b)) ^ (-1 : ℤ) *
          trV D (spMap g ≫ (D.c a).left) (j 1) (i₀ a) ^ (1 : ℤ) * trV D (spMap g ≫ (D.c b).left) (j 2) (i₀ b) ^ (1 : ℤ) *
          trV D (spMap g ≫ eSec D.P.A) (j 3) i ^ (-1 : ℤ) := by
      rw [← cT_left, ← cT_left, ← cT_left, ← zero_left]
      exact Fin.prod_univ_four _
    rw [rigV_trans h3 (hi trivial)]
    exact (congrArg (fun z => z * gm (𝟙 (Sp (intO C))) (gen _) ⊤ (unitOn (u a b)) * k (t a b)) e0).trans
      (gkey _ _ _ _ _ _ _ _ _ _ h1)
  have T : ∀ {J JK}, Good D.P.L (gen (intO C)) J → Good D.P.L (gen (FractionRing R)) JK →
      (∀ x : Sp R ⟶ D.P.A.left, x ≫ D.P.A.hom = 𝟙 _ → JK (jK R ≫ x) = J (spMap g ≫ x)) → ∀ a b,
      Rel g (val (D.tau a b) (𝟙 (Sp (FractionRing R))) (gen _) JK)
        (val (Z := Sp (intO C)) (e a b) (𝟙 (Sp (intO C))) (gen _) J * k (t a b)) := by
    intro J JK hJ hJK hK a b
    have p : ∀ χ, Rel g (val (D.psi χ) (𝟙 (Sp (FractionRing R))) (gen _) JK) (Ψ χ (J (spMap g ≫ (D.c χ).left))) := fun χ => by
      rw [val_of (D.psi χ) (𝟙 (Sp (FractionRing R))) _ JK (fun _ => J (spMap g ≫ (D.c χ).left)) fun _ =>
        (congrArg JK ((Category.id_comp _).trans (xK_eq χ))).trans (hK _ (Over.w _))]
      exact rel_psi (hJ (spMap g ≫ (D.c χ).left)) (hi₀ χ) (hne χ _ (hr₀ χ)) (hy χ)
    have q : Rel g (val D.rigK (𝟙 (Sp (FractionRing R))) (gen _) JK) (rigV D g (J (spMap g ≫ eSec D.P.A))) := by
      rw [show val D.rigK (𝟙 (Sp (FractionRing R))) (gen _) JK = _ from val_pull hJK _ _ _]
      exact rel_val hJ hK D.rig (𝟙 (Sp R)) (fun _ => (congrArg (· ≫ D.P.A.hom) (Category.id_comp _)).trans (Over.w η[D.P.A]))
        ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.comp_id _).symm
    refine Rel.congr ?_ (PeriodBalance.val_tau D _ hJK a b).symm
    refine (E a b _ (hJ.mem _ (𝟙 (Sp (intO C))))).symm ▸ ?_
    simp only [biφ, Category.id_comp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, cT_left, zero_left]
    exact (((p _).mul (p _).inv).mul (p _).inv).mul q.inv
  refine ⟨e, ⟨he, fun a b => corr_of_val_gen hL fun J hJ => ?_, fun a a' b => corr_of_val_gen hL fun J hJ => ?_,
    fun x w hw h₀ a b => corr_of_val_gen hL fun J hJ => ?_⟩, fun a b j r₁ r₂ r₃ h₁ h₂ h₃ h₄ => ?_⟩
  · obtain ⟨JK, hJK, hK⟩ := exists_goodK (g := g) hJ
    have h₁ := T hJ hJK hK a b
    have h₂ := T hJ hJK hK b a
    have : val (D.tau a b) (𝟙 (Sp (FractionRing R))) (gen _) JK =
        val (D.tau b a) (𝟙 (Sp (FractionRing R))) (gen _) JK := by
      refine (PeriodBalance.val_tau D _ hJK a b).trans (Eq.trans ?_ (PeriodBalance.val_tau D _ hJK b a).symm)
      rw [add_comm a b]
      exact congrArg (· * _) (mul_right_comm _ _ _)
    rw [this] at h₁
    have := h₁.unique h₂
    rwa [hs b a, mul_left_inj] at this
  · obtain ⟨JK, hJK, hK⟩ := exists_goodK (g := g) hJ
    have c := rel_val hJ hK D.cub.t (lift (D.c a) (lift (D.c a') (D.c b))).left (fun _ => BetaAdd.over_sec _ _)
      (q := 𝟙 (Sp (FractionRing R)) ≫ D.pt3 a a' b) (q' := 𝟙 (Sp (intO C)) ≫ (lift (cT D (Over.mk (spMap g)) a)
        (lift (cT D (Over.mk (spMap g)) a') (cT D (Over.mk (spMap g)) b))).left)
      (by simp [DegPre.pt3, ← CartesianMonoidalCategory.comp_lift]) (by simp [← CartesianMonoidalCategory.comp_lift])
    have h₁ := (T hJ hJK hK (a + a') b).mul c
    have h₂ := (T hJ hJK hK a b).mul (T hJ hJK hK a' b)
    have := (val_mul hJK _ _ _).symm.trans ((val_corr hJK (hD a a' b) (𝟙 (Sp (FractionRing R)))).trans (val_mul hJK _ _ _))
    have := (h₁.congr ((congrArg (_ * ·) (val_pull hJK _ _ _).symm).trans this)).unique h₂
    refine (val_mul hJ _ _ _).trans (Eq.trans ?_ (val_mul hJ _ _ _).symm)
    rw [hm, map_mul, mul_right_comm] at this
    have := mul_right_cancel (this.trans (_root_.mul_mul_mul_comm _ _ _ _))
    exact (congrArg (_ * ·) (val_pull hJ _ _ _)).trans this
  · obtain ⟨JK, hJK, hK⟩ := exists_goodK (g := g) hJ
    have c := rel_val hJ hK w (lift (D.c a) (D.c b)).left (fun n => by fin_cases n <;> exact BetaAdd.over_sec _ _)
      (q := 𝟙 (Sp (FractionRing R)) ≫ D.pt2 a b) (q' := 𝟙 (Sp (intO C)) ≫ (lift (cT D (Over.mk (spMap g)) a) (cT D (Over.mk (spMap g)) b)).left)
      (by simp [DegPre.pt2, ← CartesianMonoidalCategory.comp_lift]) (by simp [← CartesianMonoidalCategory.comp_lift])
    have h₁ := (T hJ hJK hK (x • a) b).mul c
    have h₂ := T hJ hJK hK a (star x • b)
    have := (val_mul hJK _ _ _).symm.trans (val_corr hJK (oa.tau_bal x w hw h₀ a b) (𝟙 (Sp (FractionRing R))))
    have := (h₁.congr ((congrArg (_ * ·) (val_pull hJK _ _ _).symm).trans this)).unique h₂
    refine (val_mul hJ _ _ _).trans ?_
    rw [hb, mul_right_comm, mul_left_inj] at this
    exact (congrArg (_ * ·) (val_pull hJ _ _ _)).trans this
  · have ht : ⊤ ≤ LB.wchart D.P.L (biφ D (Over.mk (spMap g)) a b) j :=
      fun z _ => Set.mem_iInter.2 fun n => by
        fin_cases n
        · exact (congrArg (fun q => q z ∈ D.P.L.U _) (cT_left (a + b))).mpr (h₁.1 trivial)
        · exact (congrArg (fun q => q z ∈ D.P.L.U _) (cT_left a)).mpr (h₂.1 trivial)
        · exact (congrArg (fun q => q z ∈ D.P.L.U _) (cT_left b)).mpr (h₃.1 trivial)
        · exact (congrArg (fun q => q z ∈ D.P.L.U _) (zero_left (D := D) (g := g))).mpr (h₄ trivial)
    have p : ∀ {χ n r}, CoordAt D χ n r → (Ψ χ n).val = κ (g r) := fun {χ n r} h => by
      have h0 := hne χ r ((psiCoord_iff _ _).2 ⟨n, h⟩)
      have := (rel_psi (h.1 trivial) (hi₀ χ) (hne χ _ (hr₀ χ)) (hy χ)).unique
        (rel_psi (h.1 trivial) h h0 (y := (isUnit_toStk h0).unit) rfl)
      rw [show trV D (spMap g ≫ (D.c χ).left) n n = 1 from gm_self hL _ _ (h.1 trivial), inv_one, _root_.one_mul] at this
      exact (congrArg Units.val this).trans (hκ _).symm
    have h₅ := E a b j (ht trivial)
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq] at h₅
    have h₆ := congrArg Units.val h₅
    simp only [Units.val_mul, p h₁, p h₂, p h₃, rigV_val h₄, ← hκ] at h₆
    have h₇ := (hκ _).trans ((toStk_valR ht ((e a b).s j).val).trans (gs_unit _ _ _ (ht trivial) _))
    apply κ.injective
    rw [← h₆, map_mul, map_mul, map_mul, map_mul]
    erw [h₇]
    change _ * κ (t a b) * _ * _ * _ = κ (t a b) * _ * _ * _ * _
    ring
end GlobalTheory.LocM.Per
