-- Prove2me | solution 1 for UpperTheory.weight_units_section_at_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:55:14.037208+00:00
-- url     : https://prove2.me/submissions/0711d099-61b2-401e-9605-2108d8c8aa9d

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_33.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusStableGoodOpenOfWeightUnits
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_fa.hex_33.Def_Development_AutomorphicArithmetic_DivisorFrames_WeightUnitsSectionAtPoint
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_ExtendLineBundle_exists_section
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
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
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_eb.hex_21.Thm_GlobalTheory_SS_TorusSlice_appLE_comp_top
import Theorems.hex_f8.hex_58.Thm_GlobalTheory_SS_TorusSlice_ch_comp
import Theorems.hex_45.hex_98.Thm_GlobalTheory_SS_TorusSlice_ch_eq
import Theorems.hex_34.hex_5a.Thm_GlobalTheory_SS_TorusSlice_ch_mul
import Theorems.hex_f7.hex_e6.Thm_GlobalTheory_SS_TorusSlice_exists_of_basis
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_SS_TorusSlice_exists_point
import Theorems.hex_71.hex_44.Thm_GlobalTheory_SS_TorusSlice_ext_basis
import Theorems.hex_e2.hex_84.Thm_GlobalTheory_SS_TorusSlice_goodOpen_of_equivar
import Theorems.hex_8e.hex_a3.Thm_GlobalTheory_SS_TorusSlice_isOpenImmersion_sweep
import Theorems.hex_c8.hex_11.Thm_GlobalTheory_SecAff_exists_lift
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_SmallExtLift_exists_lift
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_00.hex_09.Thm_GlobalTheory_Vert_VertDiv_cls_add
import Theorems.hex_ce.hex_95.Thm_GlobalTheory_Vert_VertDiv_cls_const
import Theorems.hex_f2.hex_9c.Thm_GlobalTheory_Vert_VertDiv_cls_neg
import Theorems.hex_61.hex_8c.Thm_GlobalTheory_Vert_VertDiv_cls_ofEff
import Theorems.hex_ad.hex_19.Thm_GlobalTheory_Vert_VertDiv_cls_pull
import Theorems.hex_c8.hex_04.Thm_GlobalTheory_Vert_VertDiv_cls_zero
import Theorems.hex_fd.hex_73.Thm_GlobalTheory_Vert_VertDiv_vCls_cls
import Theorems.hex_1d.hex_60.Thm_GlobalTheory_Vert_firstChernPic_class
import Theorems.hex_b6.hex_22.Thm_GlobalTheory_Vert_smallPicEquiv_smallCls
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
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_34.hex_13.Thm_GlobalTheory_isIntegral_pullback_of_smooth
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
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
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero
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
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_add
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_const
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_neg
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_ofEff
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_pull
attribute [local simp] GlobalTheory.Vert.VertDiv.cls_zero
attribute [local simp] GlobalTheory.Vert.VertDiv.vCls_cls
attribute [local simp] GlobalTheory.Vert.firstChernPic_class
attribute [local simp] GlobalTheory.Vert.smallPicEquiv_smallCls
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
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
open GlobalTheory.SS.TorusSlice
private theorem goodOpen_of_unit_point {S : Scheme.{0}} {X : Type} [AddCommGroup X] [Module.Finite ℤ X]
    {G Y Z₀ : Over S} [GrpObj G]
    (i : splitTorus S X ⟶ G) [IsMonHom i] (j : Y ⟶ G) [IsOpenImmersion j.left] [QuasiCompact j.left] [IsAffine Y.left]
    (σ : Y ⟶ splitTorus S X) (hσ : Equivar i j σ) (y : Z₀ ⟶ Y) (hy : y ≫ σ = 1) :
    ∃ V, GoodOpen i V ∧ ∀ s, (y ≫ j).left s ∈ V := by
  let T := splitTorus S X
  let Y₁ := pullback σ η[T]
  let e : Y₁ ⟶ Y := pullback.fst _ _
  have he : IsPullback e (toUnit Y₁) σ η[T] := by
    rw [toUnit_unique (toUnit Y₁) (pullback.snd σ η[T])]
    exact IsPullback.of_hasPullback _ _
  have he1 : e ≫ σ = 1 := he.w
  have hη : IsClosedImmersion (η[T]).left := by
    have : IsClosedImmersion ((η[T]).left ≫ T.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsClosedImmersion (𝟙 S))
    exact IsClosedImmersion.of_comp (η[T]).left T.hom
  have : IsAffineHom e.left := MorphismProperty.of_isPullback (P := @IsAffineHom) (he.map (Over.forget S)).flip
    (inferInstanceAs (IsAffineHom (η[T]).left))
  have : IsAffine Y₁.left := isAffine_of_isAffineHom e.left
  have : IsAffineHom (snd T Y₁).left := inferInstanceAs (IsAffineHom (pullback.snd T.hom Y₁.hom))
  have : IsAffine (T ⊗ Y₁).left := isAffine_of_isAffineHom (snd T Y₁).left
  have := isOpenImmersion_sweep i j σ hσ e he
  refine ⟨_, goodOpen_of_equivar i ((fst T Y₁ ≫ i) * (snd T Y₁ ≫ e ≫ j)) (fst T Y₁) (fun Z t p p' h => ?_)
    (fun Z t p => ⟨lift (t * (p ≫ fst _ _)) (p ≫ snd _ _), ?_⟩), fun s => ?_⟩
  · have h1 : (p' ≫ snd T Y₁ ≫ e) ≫ j =
        (((p' ≫ fst T Y₁)⁻¹ * (t * (p ≫ fst T Y₁))) ≫ i) * ((p ≫ snd T Y₁ ≫ e) ≫ j) := by
      simp only [MonObj.comp_mul] at h
      rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, _root_.mul_assoc, eq_inv_mul_iff_mul_eq, _root_.mul_assoc]
      simpa using h
    have h2 := hσ _ _ _ _ h1
    simp only [Category.assoc, he1, MonObj.comp_one, _root_.mul_one] at h2
    exact (eq_inv_mul_iff_mul_eq.1 h2 ▸ (_root_.mul_one _).symm)
  · simp [MonObj.comp_mul, MonObj.mul_comp, _root_.mul_assoc]
  · obtain ⟨y₁, hy₁, -⟩ := he.exists_lift y (toUnit _) hy
    have : y ≫ j = lift 1 y₁ ≫ ((fst T Y₁ ≫ i) * (snd T Y₁ ≫ e ≫ j)) := by
      simp [MonObj.comp_mul, reassoc_of% hy₁]
    rw [this, Scheme.Hom.image_top_eq_opensRange, Over.comp_left, Scheme.Hom.comp_apply]
    exact ⟨_, rfl⟩
private theorem exists_section {S B : Scheme.{0}} {X : Type} [AddCommGroup X] [Module.Free ℤ X]
    (p : B ⟶ S) (r : S ⟶ B) (h : p ≫ r = 𝟙 _) (t : Over.mk p ⟶ splitTorus S X) :
    ∃ c : 𝟙_ (Over S) ⟶ splitTorus S X, toUnit _ ≫ c = t := by
  let b := Module.Free.chooseBasis ℤ X
  obtain ⟨c, hc⟩ := exists_of_basis (Z := 𝟙_ (Over S)) b fun n =>
    Units.map r.appTop.hom.toMonoidHom (splitTorusPointsEquiv S X _ t (Multiplicative.ofAdd (b n)))
  refine ⟨c, ext_basis b fun n => ?_⟩
  have e : (toUnit (Over.mk p)).left = p := (Category.comp_id _).symm.trans (Over.w (toUnit (Over.mk p)))
  have e2 := congrArg (fun φ : B ⟶ B => φ.appTop.hom (ch t (b n))) h
  rw [ch_comp, hc, e]
  rw [ch_eq] at e2 ⊢
  simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at e2
  exact e2
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
open GlobalTheory.SS.TorusSlice
namespace UpperTheory
theorem _root_.solution :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)], IsCurve k C →
        ∀ (G : Over C) [GrpObj G], IsSemiAbelian G → ∀ (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (u : splitTorus C X ⟶ G), IsMonHom u →
        (∀ (χ : X) (s : C), ∃ (U : G.left.Opens) (f : Γ(G.left, U)), (∃ y ∈ U, G.hom y = s) ∧ IsUnit f ∧ Wt u U f χ) →
        ∀ p : Sp k ⟶ C, p ≫ strHom k C = 𝟙 _ → ∃ (V : G.left.Opens) (w : Over.mk p ⟶ G), GoodOpen u V ∧ ⊤ ≤ w.left ⁻¹ᵁ V := by
  intro k _ _ C _ hC G _ hG X _ _ _ i hi H p hp
  have := hG.smooth
  have := hG.geomConnected
  have : Smooth (strHom k C) := have := hC.1; SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian (G.hom ≫ strHom k C)
  let b := Module.Free.chooseBasis ℤ X
  let pt : Sp k := IsLocalRing.closedPoint k
  choose U u hne hu hw using fun χ => H χ (p pt)
  let F : Over (Sp k) := Over.mk (pullback.snd G.hom p)
  let φ : F.left ⟶ G.left := pullback.fst G.hom p
  have : IsIntegral F.left := GlobalTheory.isIntegral_pullback_of_smooth G.hom p
  have : LocallyOfFiniteType F.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom p))
  let O : G.left.Opens := ⟨⋂ n, (U (b n) : G.left.Opens),
    isOpen_iInter_of_finite fun n => TopologicalSpace.Opens.isOpen _⟩
  have hd : Dense (⋂ n, ((φ ⁻¹ᵁ U (b n) : F.left.Opens) : Set F.left)) := by
    have aux : ∀ (s : Finset (Module.Free.ChooseBasisIndex ℤ X)) (f : _ → Set F.left), (∀ n, IsOpen (f n)) →
        (∀ n, Dense (f n)) → Dense (⋂ n ∈ s, f n) := fun s f h1 h2 => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih =>
        rw [Finset.set_biInter_insert]
        exact (h2 a).inter_of_isOpen_left ih (h1 a)
    suffices h : ∀ n, Dense ((φ ⁻¹ᵁ U (b n) : F.left.Opens) : Set F.left) by
      simpa using aux Finset.univ _ (fun n => TopologicalSpace.Opens.isOpen _) h
    intro n
    obtain ⟨y, hy, e⟩ := hne (b n)
    obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := G.hom) (g := p) y pt e
    exact (TopologicalSpace.Opens.isOpen _).dense ⟨z, show φ z ∈ U (b n) from hz ▸ hy⟩
  obtain ⟨q, hq⟩ := exists_point F hd.nonempty
    (isOpen_iInter_of_finite fun n => TopologicalSpace.Opens.isOpen _).isLocallyClosed
  let w : Over.mk p ⟶ G := Over.homMk (q.left ≫ φ) (by
    have := Over.w q
    change (q.left ≫ pullback.fst G.hom p) ≫ G.hom = p
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ p) this).trans (Category.id_comp _))
  have hO : w.left pt ∈ O := Set.mem_iInter.2 fun n => by
    change (q.left ≫ φ) pt ∈ U (b n)
    rw [Scheme.Hom.comp_apply]
    exact Set.mem_iInter.1 (hq pt) n
  obtain ⟨Y₀, hY₀, hpY, hYO⟩ := exists_isAffineOpen_mem_and_subset hO
  let Y : Over C := Over.mk (Y₀.ι ≫ G.hom)
  let j : Y ⟶ G := Over.homMk Y₀.ι rfl
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion Y₀.ι)
  have : QuasiCompact j.left := inferInstance
  have : IsAffine Y.left := hY₀
  have hr : Set.range w.left ⊆ Set.range Y₀.ι := by
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim (α := PrimeSpectrum k) s pt]
    exact hpY
  let y₀ : Over.mk p ⟶ Y := Over.homMk (IsOpenImmersion.lift Y₀.ι w.left hr)
    ((IsOpenImmersion.lift_fac_assoc _ _ hr _).trans (Over.w w))
  have hy₀ : y₀ ≫ j = w := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ hr)
  have hle : ∀ n, ⊤ ≤ j.left ⁻¹ᵁ U (b n) := fun n z _ => Set.mem_iInter.1 (hYO z.2) n
  obtain ⟨σ₀, hσ⟩ := exists_of_basis (Z := Y) b fun n =>
    ((hu (b n)).map (j.left.appLE (U (b n)) ⊤ (hle n)).hom).unit
  have hE : Equivar i j σ₀ := fun Z t a a' h => ext_basis b fun n => by
    have pre : ∀ c : Z ⟶ Y, ⊤ ≤ (c ≫ j).left ⁻¹ᵁ U (b n) := fun c z _ => by
      change (c ≫ j).left z ∈ U (b n)
      rw [Over.comp_left, Scheme.Hom.comp_apply]
      exact hle n (Set.mem_univ _)
    have := hw (b n) Z t (a ≫ j) (h ▸ pre a') (pre a)
    rw [appLE_comp_top a' _ _ h.symm _ _ (hle n), appLE_comp_top a _ _ rfl _ _ (hle n)] at this
    rw [ch_mul, ch_comp, ch_comp, hσ, IsUnit.unit_spec]
    exact this
  obtain ⟨c, hc⟩ := exists_section p (strHom k C) hp (y₀ ≫ σ₀)⁻¹
  let σ : Y ⟶ splitTorus C X := σ₀ * (toUnit Y ≫ c)
  have hσ' : Equivar i j σ := fun Z t a a' h => by
    simp only [σ, MonObj.comp_mul, hE Z t a a' h, _root_.mul_assoc]
    rw [← Category.assoc, ← Category.assoc a, toUnit_unique (a' ≫ toUnit Y) (a ≫ toUnit Y)]
  have hy : y₀ ≫ σ = 1 := by
    simp only [σ, MonObj.comp_mul]
    rw [← Category.assoc, toUnit_unique (y₀ ≫ toUnit Y) (toUnit _), hc, mul_inv_cancel]
  obtain ⟨V, hV, hpV⟩ := goodOpen_of_unit_point i j σ hσ' y₀ hy
  rw [hy₀] at hpV
  exact ⟨V, w, hV, fun s _ => hpV s⟩
end UpperTheory
