-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Coef.FibN.fibre_schwartzN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:58:31.501466+00:00
-- url     : https://prove2.me/submissions/3ed137eb-3e23-4dae-8b7e-7b169a0c7adc

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_50.hex_92.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensor
import Definitions.hex_b8.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HermitianMatricesLocallyCompactBorel
import Definitions.hex_11.hex_63.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramRightActionIdentities
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_5e.hex_a3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdeleHaarMapEqScaledVolumeStatement
import Definitions.hex_6c.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUniqueSquareRootNearOneStatement
import Definitions.hex_49.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformLowerBoundNearInjectiveStatement
import Definitions.hex_0e.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralUniformNearParameterStatement
import Definitions.hex_e8.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsBumpWithNonzeroIntegralStatement
import Definitions.hex_15.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalGramFibrationUniqueStatement
import Definitions.hex_75.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanGramFibreMeasureFormula
import Theorems.hex_96.hex_87.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_FibN_orbit_section
import Theorems.hex_ce.hex_36.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_FibN_family_core
import Theorems.hex_c8.hex_09.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_FibN_exists_fin_point
import Theorems.hex_40.hex_76.Thm_GlobalTheory_CompanionTheory_SiegelND_Coef_FibN_rmulHom_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_eb.hex_72.Thm_GlobalTheory_CompanionTheory_SW_GramAlg_gram_algebra
import Theorems.hex_ca.hex_c1.Thm_GlobalTheory_CompanionTheory_SW_HermTop_herm_top
import Theorems.hex_4c.hex_04.Thm_GlobalTheory_CompanionTheory_SW_KUnits_units_val_isOpenEmbedding
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_ef.hex_1f.Thm_GlobalTheory_Cont_IsExtAt_eventually
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_5d.hex_53.Thm_GlobalTheory_MixModel_adj_gA
import Theorems.hex_e9.hex_bf.Thm_GlobalTheory_MixModel_adj_giA
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul
import Theorems.hex_40.hex_21.Thm_GlobalTheory_MixModel_adj_neg
import Theorems.hex_53.hex_12.Thm_GlobalTheory_MixModel_adj_one
import Theorems.hex_1a.hex_7c.Thm_GlobalTheory_MixModel_adj_smul
import Theorems.hex_0a.hex_81.Thm_GlobalTheory_MixModel_adj_sub
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_MixModel_adj_zero
import Theorems.hex_e2.hex_a5.Thm_GlobalTheory_MixModel_cA_half
import Theorems.hex_12.hex_a4.Thm_GlobalTheory_MixModel_gA_giA_cancel
import Theorems.hex_c9.hex_88.Thm_GlobalTheory_MixModel_gA_mul_giA
import Theorems.hex_28.hex_a9.Thm_GlobalTheory_MixModel_giA_gA_cancel
import Theorems.hex_dc.hex_7f.Thm_GlobalTheory_MixModel_mt_ofMat
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_b0.hex_59.Thm_GlobalTheory_MixModel_rat_add
import Theorems.hex_94.hex_98.Thm_GlobalTheory_MixModel_rat_neg
import Theorems.hex_cb.hex_7b.Thm_GlobalTheory_MixModel_rat_smul
import Theorems.hex_8d.hex_04.Thm_GlobalTheory_MixModel_rat_sub
import Theorems.hex_41.hex_af.Thm_GlobalTheory_MixModel_rat_zero
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_2b.hex_21.Thm_GlobalTheory_T_coordinate_haar_measure
import Theorems.hex_68.hex_86.Thm_GlobalTheory_T_exists_bump_with_nonzero_integral
import Theorems.hex_01.hex_88.Thm_GlobalTheory_T_infinite_adele_haar_map_eq_scaled_volume
import Theorems.hex_0d.hex_5f.Thm_GlobalTheory_T_infinite_adeles_local_ring_totally_real
import Theorems.hex_4c.hex_8b.Thm_GlobalTheory_T_local_gram_fibration_unique
import Theorems.hex_db.hex_91.Thm_GlobalTheory_T_tensor_locally_compact_ring
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj
attribute [local simp] GlobalTheory.MixModel.adj_gA
attribute [local simp] GlobalTheory.MixModel.adj_giA
attribute [local simp] GlobalTheory.MixModel.adj_mul
attribute [local simp] GlobalTheory.MixModel.adj_neg
attribute [local simp] GlobalTheory.MixModel.adj_one
attribute [local simp] GlobalTheory.MixModel.adj_smul
attribute [local simp] GlobalTheory.MixModel.adj_sub
attribute [local simp] GlobalTheory.MixModel.adj_zero
attribute [local simp] GlobalTheory.MixModel.cA_half
attribute [local simp] GlobalTheory.MixModel.gA_giA_cancel
attribute [local simp] GlobalTheory.MixModel.gA_mul_giA
attribute [local simp] GlobalTheory.MixModel.giA_gA_cancel
attribute [local simp] GlobalTheory.MixModel.mt_ofMat
attribute [local simp] GlobalTheory.MixModel.mt_one
attribute [local simp] GlobalTheory.MixModel.rat_add
attribute [local simp] GlobalTheory.MixModel.rat_neg
attribute [local simp] GlobalTheory.MixModel.rat_smul
attribute [local simp] GlobalTheory.MixModel.rat_sub
attribute [local simp] GlobalTheory.MixModel.rat_zero
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal NNReal Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.FibN
namespace GlobalTheory.CompanionTheory.SiegelND.Coef.FibN
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (M : ℕ) (J : Matrix (Fin M) (Fin M) E) (hJ : IsHermND σ J) (n : ℕ), 2 * n < M → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (laminf : Measure (Ainf F)), GlobalTheory.CompanionTheory.SW.IsStdInf laminf → ∀ minf : HermR (Ainf F) σ n → Measure (Fin n → Fin M → Ainf F ⊗[F] E), GlobalTheory.CompanionTheory.SW.IsGramFib (Ainf F) σ J n (GlobalTheory.CompanionTheory.SW.coordW (Ainf F) b laminf n M) (GlobalTheory.CompanionTheory.SW.coordHerm (Ainf F) σ b laminf n) minf → ∀ c : HermR (Ainf F) σ n, IsUnit (c : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det → ∀ φ : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ, IsSchwartzArch φ → Measurable φ ∧ (∀ᶠ s in nhds c, Integrable φ (minf s)) ∧ ContinuousAt (fun s => ∫ X, φ X ∂(minf s)) c := by
  intro F E _ _ _ _ _ σ hCM M J hJ n hn d b laminf hlam minf hm c hc φ hφ
  have hlH : laminf.IsAddHaarMeasure := hlam.1
  have hloc := GlobalTheory.T.infinite_adeles_local_ring_totally_real F hCM.1
  obtain ⟨ρ, e0, -, he0, -⟩ := GlobalTheory.T.infinite_adele_haar_map_eq_scaled_volume F hCM.1
  obtain ⟨hTR, hLC, hSC, hT2, -⟩ := id hloc
  haveI := hTR
  haveI := hLC
  haveI := hSC
  haveI := hT2
  haveI : BorelSpace (Ainf F) := ⟨rfl⟩
  obtain ⟨i1, i2, i3, i4, hsc, -, hrepr, hB, -, hgc⟩ := GlobalTheory.T.tensor_locally_compact_ring F E σ hCM (Ainf F)
  haveI := hB n M
  obtain ⟨hLH, hSH, hT2H, hBH, -⟩ := GlobalTheory.CompanionTheory.SW.HermTop.herm_top F E σ hCM (Ainf F) n
  haveI := hLH
  haveI := hSH
  haveI := hT2H
  haveI := hBH
  obtain ⟨-, hW, hH⟩ := GlobalTheory.T.coordinate_haar_measure F E σ hCM (Ainf F) d b laminf hlH
  haveI := hW n M
  haveI := hH n
  obtain ⟨halg, hcomp, hone, hmem, -⟩ := GlobalTheory.CompanionTheory.SW.GramAlg.gram_algebra F E σ hCM M J hJ (Ainf F) n
  have hKu := GlobalTheory.CompanionTheory.SW.KUnits.units_val_isOpenEmbedding F E σ hCM (Ainf F) hloc
  obtain ⟨N, e, he, hes, f, hf⟩ := hφ
  have hφe : φ = fun x => f (e x) := funext hf
  have hφc : Continuous φ := by rw [hφe]; exact f.continuous.comp he
  refine ⟨hφc.measurable, ?_⟩

  let H1 := (hrepr d b).homeomorph
  let H2 : (Fin d → Ainf F) ≃ₜ (Fin d → InfinitePlace F → ℝ) :=
    Homeomorph.piCongrRight fun _ => he0.homeomorph
  let Hc := H1.trans H2
  let ε : (Ainf F ⊗[F] E) ≃+ (Fin d → InfinitePlace F → ℝ) :=
    { Hc.toEquiv with
      map_add' := by
        intro x y
        funext k w
        show e0 ((Algebra.TensorProduct.basis (Ainf F) b).repr (x + y) k) w =
          e0 ((Algebra.TensorProduct.basis (Ainf F) b).repr x k) w +
            e0 ((Algebra.TensorProduct.basis (Ainf F) b).repr y k) w
        simp only [map_add, Finsupp.add_apply, Pi.add_apply] }
  have hεc : Continuous ε := Hc.continuous
  have hεs : Continuous ε.symm := Hc.symm.continuous
  let ψ := matCoords ε n
  have hψ : Continuous ψ := continuous_pi fun i => continuous_pi fun j =>
    hεc.comp ((continuous_apply j).comp (continuous_apply i))
  have hψ' : Continuous ψ.symm := continuous_pi fun i => continuous_pi fun j =>
    hεs.comp ((continuous_apply j).comp (continuous_apply i))

  let ad : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E) → Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E) :=
    HeckeCharacterZeroLocus.SiegelWeilU.cT (sigR (Ainf F) σ)
  have hadc : Continuous ad := continuous_pi fun i => continuous_pi fun j =>
    hsc.comp ((continuous_apply i).comp (continuous_apply j))
  have hadm : ∀ x y, ad (x * y) = ad y * ad x := fun x y => HeckeCharacterZeroLocus.SiegelWeilU.cT_mul _ _ _
  have had1 : ad 1 = 1 := by
    show HeckeCharacterZeroLocus.SiegelWeilU.cT _ _ = _
    unfold HeckeCharacterZeroLocus.SiegelWeilU.cT
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.transpose_one]
  have hherm : ∀ s : HermR (Ainf F) σ n, ad (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) = s := by
    intro s
    ext i j
    exact s.2 i j
  obtain ⟨t, ht1, ht2⟩ := orbit_section _ _ ψ hψ hψ' ad hadc hadm had1
    (c : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) (c : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E))⁻¹
    (Matrix.mul_nonsing_inv _ hc) (Matrix.nonsing_inv_mul _ hc) (hherm c)
  have hι : Filter.Tendsto (fun s : HermR (Ainf F) σ n => (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E))) (nhds c)
      (nhdsWithin (c : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) {s | ad s = s}) :=
    tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto c, Filter.Eventually.of_forall hherm⟩
  have hT1 := ht1.comp hι
  have hT2' := hι.eventually ht2

  let Bl : Set (HermR (Ainf F) σ n) := {S | IsUnit (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det}
  have hBo : IsOpen Bl := by
    have : Bl = (fun S : HermR (Ainf F) σ n => (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det) ⁻¹'
        Set.range (Units.val : (Ainf F ⊗[F] E)ˣ → Ainf F ⊗[F] E) := by
      ext S
      rfl
    rw [this]
    exact hKu.isOpen_range.preimage continuous_subtype_val.matrix_det
  have hev := hT2'.and (hBo.mem_nhds hc)
  obtain ⟨O, hOs, hOo, hcO⟩ := eventually_nhds_iff.1 hev
  set μ := GlobalTheory.CompanionTheory.SW.coordW (Ainf F) b laminf n M with hμ
  set ν := GlobalTheory.CompanionTheory.SW.coordHerm (Ainf F) σ b laminf n with hν
  have hm' : IsFibreFamily μ (gramR (Ainf F) σ J) Subtype.val {X | IsUnit (gramR (Ainf F) σ J X).det} ν Bl minf := hm
  haveI hμe : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ he hes
  let W0 : (Fin N → ℝ) → ℝ := fun y => (1 + ‖y‖) ^ (-((N + 1 : ℕ) : ℝ))
  have hW0m : Measurable W0 := (measurable_const.add measurable_norm).pow_const _
  have hWi : Integrable W0 (μ.map e) := integrable_one_add_norm (by simp)
  have hlin : ∫⁻ x, ENNReal.ofReal (W0 (e x)) ∂μ ≠ ⊤ := by
    have h1 := ((hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => by positivity)).1 hWi.2).ne
    rwa [lintegral_map (f := fun y => ENNReal.ofReal (W0 y)) (ENNReal.measurable_ofReal.comp hW0m) he.measurable] at h1
  have hOm : MeasurableSet O := MeasurableSpace.measurableSet_generateFrom hOo
  have hOp : ν O ≠ 0 := (hH n).toIsOpenPosMeasure.open_pos O hOo ⟨c, hcO⟩
  obtain ⟨s0, hs0O, hs0fin⟩ := exists_fin_point μ ν _ minf (fun x => ENNReal.ofReal (W0 (e x)))
    (hm'.2.1 _ (ENNReal.measurable_ofReal.comp (hW0m.comp he.measurable))) hlin O hOm hOp
  have hdetO : ∀ s ∈ O, IsUnit (t (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E))).det := by
    intro s hs
    have h1 := (hOs s hs).1
    have h2 : IsUnit (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det := (hOs s hs).2
    have h3 : IsUnit (ad (t (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E))) *
        (c : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) * t (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E))).det := by
      rw [h1]; exact h2
    rw [Matrix.det_mul] at h3
    exact isUnit_of_mul_isUnit_right h3
  set g0 := t (s0 : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) with hg0
  have hg0d : IsUnit g0.det := hdetO s0 hs0O
  have hgi1 : g0 * g0⁻¹ = 1 := Matrix.mul_nonsing_inv g0 hg0d
  have hgi2 : g0⁻¹ * g0 = 1 := Matrix.nonsing_inv_mul g0 hg0d
  have hgid : IsUnit (g0⁻¹).det := Matrix.isUnit_nonsing_inv_det g0 hg0d
  let A : HermR (Ainf F) σ n → (Fin n → Fin M → Ainf F ⊗[F] E) →+ (Fin n → Fin M → Ainf F ⊗[F] E) :=
    fun s => rmulHom (Ainf F) (g0⁻¹ * t (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)))
  have hκ : ∀ s ∈ O, ∃ κ : ℝ≥0, κ ≠ 0 ∧ minf s = κ • (minf s0).map (A s) := by
    intro s hs
    have hd : IsUnit (g0⁻¹ * t (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E))).det := by
      rw [Matrix.det_mul]
      exact hgid.mul (hdetO s hs)
    obtain ⟨κ, hκ0, hκ⟩ := GlobalTheory.T.local_gram_fibration_unique F E σ hCM M J hJ (Ainf F) hloc n μ ν minf (hW n M) (hH n) hm _ hd
    refine ⟨κ, hκ0, hκ s0 s ?_⟩
    show (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) = ad _ * _ * _
    have h0 : (s0 : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) = ad g0 * c * g0 := (hOs s0 hs0O).1.symm
    have h1 : ad g0⁻¹ * ad g0 = 1 := by rw [← hadm, hgi1, had1]
    rw [hadm, h0]
    calc (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E))
        = ad (t s) * c * t s := (hOs s hs).1.symm
      _ = ad (t s) * ((ad g0⁻¹ * ad g0) * c * (g0 * g0⁻¹)) * t s := by rw [h1, hgi1, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc]
  choose! κ hκ0 hκ using hκ
  haveI : T2Space (Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) := inferInstanceAs (T2Space (Fin n → Fin n → Ainf F ⊗[F] E))
  have htc : t (c : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) = 1 :=
    tendsto_nhds_unique (tendsto_pure_nhds _ c) (hT1.mono_left (pure_le_nhds c))
  have hrc : ∀ h : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E),
      Continuous fun X : Fin n → Fin M → Ainf F ⊗[F] E => GlobalTheory.CompanionTheory.SW.rmul (Ainf F) X h := by
    intro h
    refine continuous_pi fun b => continuous_pi fun i => ?_
    simp only [GlobalTheory.CompanionTheory.SW.rmul]
    refine continuous_finset_sum _ fun k _ => ?_
    have h1 : Continuous fun Y : Fin n → Fin M → Ainf F ⊗[F] E => Y k i :=
      (continuous_apply i).comp (continuous_apply k)
    exact h1.mul continuous_const
  have hrg : ∀ X : Fin n → Fin M → Ainf F ⊗[F] E,
      Continuous fun h : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E) => GlobalTheory.CompanionTheory.SW.rmul (Ainf F) X h := by
    intro X
    refine continuous_pi fun b => continuous_pi fun i => ?_
    simp only [GlobalTheory.CompanionTheory.SW.rmul]
    refine continuous_finset_sum _ fun k _ => ?_
    have h1 : Continuous fun h : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E) => h k b :=
      (continuous_apply b).comp (continuous_apply k)
    exact continuous_const.mul h1
  have hAc : ∀ s, Continuous (A s) := fun s => hrc _
  have hAt : ∀ x, Filter.Tendsto (fun s => A s x) (nhds c) (nhds (A c x)) := by
    intro x
    have h1 : Filter.Tendsto (fun s : HermR (Ainf F) σ n => g0⁻¹ * t (s : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)))
        (nhds c) (nhds (g0⁻¹ * t (c : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)))) := by
      rw [htc]
      exact hT1.const_mul g0⁻¹
    exact ((hrg x).tendsto _).comp h1
  have hAinj : Function.Injective (A c) := by
    intro x y hxy
    have h1 : GlobalTheory.CompanionTheory.SW.rmul (Ainf F) x g0⁻¹ = GlobalTheory.CompanionTheory.SW.rmul (Ainf F) y g0⁻¹ := by
      have := hxy
      simp only [A, rmulHom_apply, htc, mul_one] at this
      exact this
    have h2 := congrArg (fun Z => GlobalTheory.CompanionTheory.SW.rmul (Ainf F) Z g0) h1
    simpa only [hcomp, hgi2, hone] using h2
  have hAm : ∀ s, Measurable (A s) := fun s => (hAc s).measurable
  by_cases h0 : minf c = 0
  · have hc0 : (minf s0).map (A c) Set.univ = 0 := by
      have h1 := congrArg (fun m : Measure _ => m Set.univ) (hκ c hcO)
      simp only [h0, Measure.coe_zero, Pi.zero_apply, Measure.smul_apply] at h1
      have h2 := h1.symm
      rw [ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at h2
      rcases h2 with h2 | h2
      · exact absurd (by simpa using h2) (hκ0 c hcO)
      · exact h2
    have hs00 : minf s0 = 0 := by
      have : (minf s0).map (A c) = 0 := Measure.measure_univ_eq_zero.1 hc0
      exact (Measure.map_eq_zero_iff (hAm c).aemeasurable).1 this
    have hz : ∀ s ∈ O, minf s = 0 := by
      intro s hs
      rw [hκ s hs, hs00]
      simp
    have hOn : O ∈ nhds c := hOo.mem_nhds hcO
    refine ⟨?_, ?_⟩
    · filter_upwards [hOn] with s hs
      rw [hz s hs]
      exact integrable_zero_measure
    · have : ContinuousAt (fun _ : HermR (Ainf F) σ n => (0 : ℂ)) c := continuousAt_const
      refine this.congr ?_
      filter_upwards [hOn] with s hs
      rw [hz s hs]
      simp
  · have hUo : IsOpen {X : Fin n → Fin M → Ainf F ⊗[F] E | IsUnit (gramR (Ainf F) σ J X).det} := by
      have : {X : Fin n → Fin M → Ainf F ⊗[F] E | IsUnit (gramR (Ainf F) σ J X).det} =
          (fun X => (gramR (Ainf F) σ J X).det) ⁻¹'
            Set.range (Units.val : (Ainf F ⊗[F] E)ˣ → Ainf F ⊗[F] E) := by
        ext X
        rfl
      rw [this]
      exact hKu.isOpen_range.preimage (hgc n M J).matrix_det
    have hsupp : minf c {X | IsUnit (gramR (Ainf F) σ J X).det}ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.2 Set.inter_subset_right) (hm'.1 c)
    obtain ⟨χ, hχc, hχs, hχU, hχ0⟩ := GlobalTheory.T.exists_bump_with_nonzero_integral _ (minf c) _ hUo hsupp h0
      (fun χ h1 h2 h3 => (hm'.2.2 χ h1 h2 h3).1 c hc)
    have hχt : ContinuousAt (fun s => ∫ x, χ x ∂(minf s)) c :=
      ((hm'.2.2 χ hχc hχs hχU).2).continuousAt (hBo.mem_nhds hc)
    have hev2 : ∀ᶠ s in nhds c, minf s = κ s • (minf s0).map (A s) := by
      filter_upwards [hOo.mem_nhds hcO] with s hs
      exact hκ s hs
    haveI : SecondCountableTopology (HermR (Ainf F) σ n) := hSH
    rw [hφe]
    exact family_core _ _ N e he hes c minf (minf s0) A κ hAc hAt hAinj hev2 hs0fin χ hχc hχs hχt hχ0 f
end GlobalTheory.CompanionTheory.SiegelND.Coef.FibN
