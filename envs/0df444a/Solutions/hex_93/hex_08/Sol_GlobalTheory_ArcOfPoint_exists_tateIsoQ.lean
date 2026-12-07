-- Prove2me | solution 1 for GlobalTheory.ArcOfPoint.exists_tateIsoQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T20:50:33.123288+00:00
-- url     : https://prove2.me/submissions/1bae6006-8c99-4349-ac18-07971a8e271c

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtIn
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_46.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrAll
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_12.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfUnifOfSubsingleton
import Definitions.hex_fb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartFiniteType
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorsionIsometryUniformisedModel
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifPull
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
import Definitions.hex_ef.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalPair
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_9a.hex_8d.Thm_GlobalTheory_AbLaw_FromCube_cube
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_b1.hex_ca.Thm_GlobalTheory_CommPairing_weilIs_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_90.hex_65.Thm_GlobalTheory_LevelCompat_qkToAkU_level
import Theorems.hex_e2.hex_63.Thm_GlobalTheory_ModelData_ModelTate_exists_level_down
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_8e.hex_73.Thm_GlobalTheory_PolAV_exists_cubical
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_03.hex_44.Thm_GlobalTheory_PsiSpread_Extends_cube
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_08.hex_83.Thm_GlobalTheory_TauTwist_QkRel_equiv_iff
import Theorems.hex_a8.hex_3b.Thm_GlobalTheory_TauTwist_QkRel_qkAct_iff
import Theorems.hex_6e.hex_79.Thm_GlobalTheory_TauTwist_QkRel_qkAdd
import Theorems.hex_66.hex_7c.Thm_GlobalTheory_TauTwist_QkRel_qkAdd_iff
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_25.hex_d9.Thm_GlobalTheory_TorusExt_qkAct_iff
import Theorems.hex_d8.hex_ec.Thm_GlobalTheory_TorusExt_qkAct_qkSmul
import Theorems.hex_c3.hex_e5.Thm_GlobalTheory_TorusExt_qkAdd_iff
import Theorems.hex_a4.hex_9d.Thm_GlobalTheory_TorusExt_qkAdd_qkAdd
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_TorusExt_qk_ext
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower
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
import Theorems.hex_b9.hex_2c.Thm_GlobalTheory_WeilCube_weilIs_pull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_9e.hex_8e.Thm_GlobalTheory_firstFiveLaws
import Theorems.hex_03.hex_86.Thm_GlobalTheory_gaussAddValFrac_algebraMap
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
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
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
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
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.gaussAddValFrac_algebraMap
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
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
noncomputable section
namespace GlobalTheory.ArcOfPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.QForm (QVal IsQ bOf)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
section Id
variable {B : Scheme.{0}} {M : LB B} {F : Type} [Field F] {K : Type} [Fintype K] {ε : K → ℤ}
private theorem exists_lift_of_isGrpPullback {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [GrpObj G]
    {f : S' ⟶ S} {φ : G'.left ⟶ G.left} (hp : IsGrpPullback G' G f φ) {T : Over S'} (u : T.left ⟶ G.left)
    (hu : u ≫ G.hom = T.hom ≫ f) : ∃ x : T ⟶ G', x.left ≫ φ = u :=
  ⟨Over.homMk (hp.1.lift u T.hom hu) (hp.1.lift_snd _ _ _), hp.1.lift_fst _ _ _⟩
private theorem eq_of_left_comp_eq_of_isGrpPullback {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [GrpObj G]
    {f : S' ⟶ S} {φ : G'.left ⟶ G.left} (hp : IsGrpPullback G' G f φ) {T : Over S'} {x x' : T ⟶ G'}
    (h : x.left ≫ φ = x'.left ≫ φ) : x = x' :=
  Over.OverMorphism.ext (hp.1.hom_ext h (by rw [Over.w x, Over.w x']))
private theorem one_left_comp_of_isGrpPullback' {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [GrpObj G]
    {f : S' ⟶ S} {φ : G'.left ⟶ G.left} (hp : IsGrpPullback G' G f φ) (T : Over S') :
    (1 : T ⟶ G').left ≫ φ = (1 : Over.mk (T.hom ≫ f) ⟶ G).left := by
  let e : Over.mk (T.hom ≫ f) ⟶ G := Over.homMk ((1 : T ⟶ G').left ≫ φ)
    (by show _ = T.hom ≫ f; rw [Category.assoc, hp.1.w, ← Category.assoc, Over.w])
  have h := hp.2 T 1 1 e e rfl rfl
  rw [_root_.mul_one] at h
  have he : e * e = e := Over.OverMorphism.ext h
  have he1 : e = 1 := by simpa using congrArg (e⁻¹ * ·) he
  exact congrArg CommaMorphism.left he1
private theorem pow_left_comp_of_isGrpPullback {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [GrpObj G]
    {f : S' ⟶ S} {φ : G'.left ⟶ G.left} (hp : IsGrpPullback G' G f φ) {T : Over S'} {x : T ⟶ G'}
    {y : Over.mk (T.hom ≫ f) ⟶ G} (h : x.left ≫ φ = y.left) (n : ℕ) : (x ^ n).left ≫ φ = (y ^ n).left := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one_left_comp_of_isGrpPullback' hp T
  | succ n ih => rw [pow_succ, pow_succ]; exact (hp.2 T _ _ _ _ ih.symm h.symm).symm
end Id
attribute [local instance] GlobalTheory.TorusExt.gtGroup
end GlobalTheory.ArcOfPoint
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcOfPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.QForm (QVal IsQ bOf)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] GlobalTheory.TorusExt.gtGroup
open GlobalTheory.ModelData.ModelTate
namespace GlobalTheory.ArcOfPoint
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (D : Datum H) {R : Type}
    [CommRing R] [IsDomain R] [CharZero R] {I : Ideal R} (hA : AdmBase R I) {t : SAB H (Sp R)} (P : PELUnif I t)
    (hT : P.TorsionIso) {S : Scheme.{0}} (t₀ : SAB H S) (z : Sp (FractionRing R) ⟶ S) (ψ : P.A.A.left ⟶ t₀.G.left)
    (hψ : IsGrpPullback P.A.A t₀.G z ψ) (lb : LBIso P.A.L (t₀.PP.L.pull ψ))
    (act : letI := H.starRing; ∀ a : 𝓞 E, (P.oA.act a).left ≫ ψ = ψ ≫ (t₀.act.act a).left)
    (C : Type) [Field C] [IsAlgClosed C] [Algebra (FractionRing R) C]
    (J : TateIso D C (Over.mk (jFK (R := R) C ≫ z) ⟶ t₀.G) (fun a g => g ≫ t₀.act.act a)
      (fun n g g' c => WeilIs t₀.G t₀.PP.L n g g' (unitOn c))) :
    ∃ I : TateIsoQ D P.D.toPre P.oD C, I.ζ = J.ζ ∧ ∀ k, 0 < k → ∀ v p (x : TFK (R := R) C ⟶ P.A.A),
      x.left ≫ ψ = (J.ev k v).left → P.ToA C k p x → QkPt.Equiv _ C p (I.ev k v) := by
  classical
  have hL : GlobalTheory.UT.LL := GlobalTheory.firstFiveLaws
  have hG : GlobalFnsSt := hL.1.globalFns
  have hC : CubeSt := hL.1.cube
  have hB : P.D.toPre.TauBimult := P.D.tau_bimult

  have hlift : ∀ n v, ∃ x : TFK (R := R) C ⟶ P.A.A, x.left ≫ ψ = (J.ev n v).left := fun n v =>
    exists_lift_of_isGrpPullback hψ _ (Over.w (J.ev n v))
  choose X hX using hlift
  have tors : ∀ n, 0 < n → ∀ v, X n v ^ n = 1 := fun n hn v =>
    eq_of_left_comp_eq_of_isGrpPullback hψ (by rw [pow_left_comp_of_isGrpPullback hψ (hX n v) n, (J.onto n hn _).2 ⟨v, rfl⟩, one_left_comp_of_isGrpPullback' hψ])
  have Xadd : ∀ n a b, X n (a + b) = X n a * X n b := fun n a b =>
    eq_of_left_comp_eq_of_isGrpPullback hψ (by rw [hX, J.add]; exact hψ.2 (TFK (R := R) C) (X n a) (X n b) (J.ev n a) (J.ev n b) (hX n a).symm (hX n b).symm)
  have Xlin : ∀ n (c : 𝓞 E) a, X n (c • a) = X n a ≫ P.oA.act c := fun n c a =>
    eq_of_left_comp_eq_of_isGrpPullback hψ (by
      rw [hX, J.lin, Over.comp_left, Over.comp_left, Category.assoc, act c, ← Category.assoc, hX])
  have Xeq : ∀ n a b, X n a = X n b ↔ J.ev n a = J.ev n b := fun n a b =>
    ⟨fun h => Over.OverMorphism.ext (by rw [← hX, ← hX, h]),
      fun h => eq_of_left_comp_eq_of_isGrpPullback hψ (by rw [hX, hX, h])⟩
  have Xtow : ∀ n m, 0 < n → 0 < m → ∀ a, X (n * m) a ^ m = X n a := fun n m hn hm a =>
    eq_of_left_comp_eq_of_isGrpPullback hψ (by rw [pow_left_comp_of_isGrpPullback hψ (hX (n * m) a) m, J.tower n m hn hm a, hX])
  have Xonto : ∀ n, 0 < n → ∀ x : TFK (R := R) C ⟶ P.A.A, x ^ n = 1 → ∃ a, X n a = x := by
    intro n hn x hx
    let y : Over.mk (jFK (R := R) C ≫ z) ⟶ t₀.G := Over.homMk (x.left ≫ ψ)
      (by show _ = (TFK (R := R) C).hom ≫ z; rw [Category.assoc, hψ.1.w, ← Category.assoc, Over.w])
    have hy : x.left ≫ ψ = y.left := rfl
    have hyn : y ^ n = 1 := Over.OverMorphism.ext (by
      rw [← pow_left_comp_of_isGrpPullback hψ hy n, hx, one_left_comp_of_isGrpPullback' hψ])
    obtain ⟨a, ha⟩ := (J.onto n hn y).1 hyn
    exact ⟨a, eq_of_left_comp_eq_of_isGrpPullback hψ (by rw [hX, ha]; exact hy.symm)⟩

  have hpt : ∀ n, 0 < n → ∀ v, ∃ p : QkPt P.D.toPre C n, P.ToA C n p (X n v) := by
    intro n hn v
    obtain ⟨f, hf, hs, -⟩ := hT C n hn
    obtain ⟨p, hp⟩ := hs _ (tors n hn v)
    exact ⟨p, (hf p _).2 hp.symm⟩
  let ev : ∀ n, D.La → QkPt P.D.toPre C n := fun n v =>
    if hn : 0 < n then Classical.choose (hpt n hn v) else GlobalTheory.TorusExt.qkZero hB C n
  have hev : ∀ n (hn : 0 < n) v, P.ToA C n (ev n v) (X n v) := fun n hn v => by
    simp only [ev, dif_pos hn]
    exact Classical.choose_spec (hpt n hn v)
  refine ⟨⟨J.ζ, J.ζ_prim, J.ζ_pow, ev, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · intro n hn a b
    obtain ⟨f, hf, -, heq, hadd, -⟩ := hT C n hn
    rw [GlobalTheory.TorusExt.qkAdd_iff hB, ← heq, hadd _ _ _ (GlobalTheory.TorusExt.qkAdd_qkAdd hB (ev n a) (ev n b)),
      ← (hf _ _).1 (hev n hn a), ← (hf _ _).1 (hev n hn b), ← (hf _ _).1 (hev n hn (a + b)), Xadd]
  · intro n hn c a
    letI := H.starRing
    obtain ⟨f, hf, -, heq, -, hact, -⟩ := hT C n hn
    rw [GlobalTheory.TorusExt.qkAct_iff hB hG P.oD, ← heq, hact _ _ _ (GlobalTheory.TorusExt.qkAct_qkSmul hB hG P.oD c (ev n a)),
      ← (hf _ _).1 (hev n hn a), ← (hf _ _).1 (hev n hn (c • a)), Xlin]
  · intro n hn a b
    obtain ⟨f, hf, -, heq, -⟩ := hT C n hn
    have key : J.ev n a = J.ev n b ↔ J.ev n (a - b) = 1 := by
      have e := J.add n (a - b) b
      rw [sub_add_cancel] at e
      rw [e]
      constructor
      · intro h; simpa using congrArg (· * (J.ev n b)⁻¹) h
      · intro h; rw [h, _root_.one_mul]
    rw [← heq, ← (hf _ _).1 (hev n hn a), ← (hf _ _).1 (hev n hn b), Xeq, key, J.ker n hn]
    exact exists_congr fun e => sub_eq_iff_eq_add'
  · intro n hn p
    obtain ⟨f, hf, -, heq, hadd, -⟩ := hT C n hn
    let pm : ℕ → QkPt P.D.toPre C n := fun m => GlobalTheory.TorusExt.qkMk hB (m • p.y) (m • p.g)
      (by rw [smul_comm, GlobalTheory.TorusExt.qk_nsmul hB, map_nsmul])
    have hadd' : ∀ q q' : QkPt P.D.toPre C n, f (GlobalTheory.TorusExt.qkAdd hB q q') = f q * f q' := fun q q' =>
      hadd _ _ _ (GlobalTheory.TorusExt.qkAdd_qkAdd hB q q')
    have h0 : f (pm 0) = 1 := by
      have e : GlobalTheory.TorusExt.qkAdd hB (pm 0) (pm 0) = pm 0 :=
        GlobalTheory.TorusExt.qk_ext (by simp [pm, GlobalTheory.TorusExt.qkAdd]) (by simp [pm, GlobalTheory.TorusExt.qkAdd])
      have h := hadd' (pm 0) (pm 0)
      rw [e] at h
      simpa using congrArg (· * (f (pm 0))⁻¹) h.symm
    have hm : ∀ m, f (pm m) = f p ^ m := by
      intro m
      induction m with
      | zero => rw [h0, pow_zero]
      | succ m ih =>
        have e : GlobalTheory.TorusExt.qkAdd hB (pm m) p = pm (m + 1) :=
          GlobalTheory.TorusExt.qk_ext (by simp [pm, GlobalTheory.TorusExt.qkAdd, succ_nsmul])
            (by simp [pm, GlobalTheory.TorusExt.qkAdd, succ_nsmul])
        rw [← e, hadd', ih, pow_succ]
    have hn0 : QkPt.Equiv P.D.toPre C (pm 0) (pm n) :=
      (GlobalTheory.TorusExt.equiv_iff hB _ _).2 ⟨p.y, by simp [pm], by simp [pm, GlobalTheory.TorusExt.qk_nsmul hB]⟩
    have htors : f p ^ n = 1 := by rw [← hm, ← (heq _ _).2 hn0, h0]
    obtain ⟨a, ha⟩ := Xonto n hn (f p) htors
    exact ⟨a, (heq _ _).1 (by rw [← (hf _ _).1 (hev n hn a), ha])⟩
  · intro n m hn hm a
    obtain ⟨q, hqy, hqg⟩ := GlobalTheory.ModelData.ModelTate.exists_level_down hB n m (ev (n * m) a)
    refine ⟨q, hqy, hqg, ?_⟩
    have hnm : 0 < n * m := Nat.mul_pos hn hm
    have hl := (GlobalTheory.LevelCompat.qkToAkU_level hL R I hA P.D P.A t.G t.semi P.U C n m (n * m) hn hm rfl q
      (ev (n * m) a) (X (n * m) a)).2 hqy hqg (hev _ hnm a)
    rw [Xtow n m hn hm a] at hl
    obtain ⟨f, hf, -, heq, -⟩ := hT C n hn
    exact (heq _ _).1 (by rw [← (hf _ _).1 hl, ← (hf _ _).1 (hev n hn a)])
  · intro n hn a b
    obtain ⟨f, hf, -, -, -, -, hweil⟩ := hT C n hn
    rw [hweil, ← (hf _ _).1 (hev n hn a), ← (hf _ _).1 (hev n hn b)]
    obtain ⟨r, hr, ⟨c⟩⟩ := GlobalTheory.PolAV_exists_cubical hC P.A
    obtain ⟨w, hw⟩ := lb
    have h := GlobalTheory.WeilCube.weilIs_pull c hG P.A.isAb t₀.PP.isLB hψ w hw (k := n) (T := TFK (R := R) C)
      (T₀ := Over.mk (jFK (R := R) C ≫ z)) (𝟙 _) (by simp) (tors n hn a) (tors n hn b)
      (by rw [Category.id_comp, hX]) (by rw [Category.id_comp, hX]) (J.isom n hn a b)
    simpa using h
  · intro k hk v p x hx hp
    obtain ⟨f, hf, -, heq, -⟩ := hT C k hk
    have e : x = X k v := eq_of_left_comp_eq_of_isGrpPullback hψ (by rw [hx, hX])
    subst e
    exact (heq _ _).1 (by rw [← (hf _ _).1 hp, ← (hf _ _).1 (hev k hk v)])
end GlobalTheory.ArcOfPoint
