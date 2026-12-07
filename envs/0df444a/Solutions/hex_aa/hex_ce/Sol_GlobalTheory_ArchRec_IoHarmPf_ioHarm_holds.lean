-- Prove2me | solution 1 for GlobalTheory.ArchRec.IoHarmPf.ioHarm_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:58:18.998555+00:00
-- url     : https://prove2.me/submissions/76bcb0a7-855c-4b9d-bc31-20ccd13b6a16

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_1f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieActionFockOperatorsScalarsTraceStatement
import Definitions.hex_c7.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilMaximalCompactFockSubstitutionCharacterStatement
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_fe.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MixedLaplacianKillsProductOfMinors
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicDiscreteSeriesLowestKTypeSmoothIrredu
import Definitions.hex_9c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeSmoothModelsOnThetaTargets
import Definitions.hex_cc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsInjectiveNonzeroVacuum
import Definitions.hex_cb.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeCoefficientWeightEqMinorWeights
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_db.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowestKTypeValuesKilledByLoweringPart
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_f9.hex_96.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_OneLeAPlLast
import Definitions.hex_30.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtEqInfMat
import Definitions.hex_ae.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypeFockMapHarmonicOfDiscreteSeries
import Theorems.hex_de.hex_0e.Thm_GlobalTheory_ArchRec_IoHarmPf_delta_hom
import Theorems.hex_92.hex_12.Thm_GlobalTheory_ArchRec_IoHarmPf_fact_hom
import Theorems.hex_a1.hex_03.Thm_GlobalTheory_ArchRec_IoHarmPf_fockT_hom
import Theorems.hex_e1.hex_e3.Thm_GlobalTheory_ArchRec_IoHarmPf_adapted_one
import Theorems.hex_c8.hex_08.Thm_GlobalTheory_ArchRec_IoHarmPf_trace_zero
import Theorems.hex_e2.hex_c0.Thm_GlobalTheory_ArchRec_IoHarmPf_offdiag
import Theorems.hex_a0.hex_7e.Thm_GlobalTheory_ArchRec_IoHarmPf_anti_conj
import Theorems.hex_54.hex_18.Thm_GlobalTheory_ArchRec_IoHarmPf_frOne_cart
import Theorems.hex_ad.hex_9c.Thm_GlobalTheory_ArchRec_IoHarmPf_frOne_onb
import Theorems.hex_3e.hex_63.Thm_GlobalTheory_ArchRec_IoHarmPf_move
import Theorems.hex_67.hex_58.Thm_GlobalTheory_ArchRec_IoHarmPf_wts
import Theorems.hex_81.hex_a2.Thm_GlobalTheory_ArchRec_IoHarmPf_one_mem_K
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_95.hex_fd.Thm_Formalism_L2_Pj_FJ_gram_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_16.hex_98.Thm_Formalism_L2_Pj_gram_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_68.hex_f8.Thm_GlobalTheory_Chain_InnerSteps_theta_pureTensorO
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_e8.hex_a0.Thm_GlobalTheory_DefLift_LowerKill_frame_mem_UH
import Theorems.hex_fc.hex_5b.Thm_GlobalTheory_DefLift_mem_of_translates
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b9.hex_91.Thm_GlobalTheory_FlagTransport_gram_eq
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_dd.hex_84.Thm_GlobalTheory_FockIndep_pureTensorO_injective
import Theorems.hex_f9.hex_f8.Thm_GlobalTheory_FockVecInj_pureTensorO_injective
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_56.hex_cd.Thm_GlobalTheory_HermitianGauss_mem_pts
import Theorems.hex_a7.hex_01.Thm_GlobalTheory_HolDict_isEnum_holPar_kapW
import Theorems.hex_29.hex_0e.Thm_GlobalTheory_HolLowOnce_lowSm_and_lowIrr
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_4e.hex_10.Thm_GlobalTheory_LettersCheck_gram_eq
import Theorems.hex_b6.hex_d2.Thm_GlobalTheory_LieFock_Jm_mul_self
import Theorems.hex_4c.hex_a4.Thm_GlobalTheory_LieScalar_one_mem_K
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_46.hex_66.Thm_GlobalTheory_LowSmooth_shape_at
import Theorems.hex_3d.hex_c2.Thm_GlobalTheory_Mem_AutSpace_infMat_mul_inv
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_Mem_RealTranslate_adAt_mem
import Theorems.hex_6c.hex_4c.Thm_GlobalTheory_Mem_RealTranslate_isRealPt_atTau
import Theorems.hex_bf.hex_c3.Thm_GlobalTheory_Mem_RealTranslate_oneP_mul
import Theorems.hex_99.hex_10.Thm_GlobalTheory_MinorHarmonic_laplacian_delta
import Theorems.hex_2a.hex_af.Thm_GlobalTheory_PointAtPlaceHom_atTau_spec
import Theorems.hex_3e.hex_08.Thm_GlobalTheory_PointAtPlaceHom_infMat_one
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_fa.hex_7b.Thm_GlobalTheory_Published_gram_eq
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_1c.hex_0f.Thm_GlobalTheory_T_lieAction_fockOperators_scalars_trace
import Theorems.hex_80.hex_e2.Thm_GlobalTheory_T_weil_maximalCompact_fock_substitution_character
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_db.hex_7c.Thm_GlobalTheory_ThetaFiresProbe_parAt_fixed
import Theorems.hex_fd.hex_af.Thm_GlobalTheory_UnitFrame_gram_eq
import Theorems.hex_b6.hex_ef.Thm_GlobalTheory_UnitarySwap_SelfDual_add
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_WeilDeriv_compAt_mt_eq_infMat
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_0f.hex_a8.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_eq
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HermitianGauss.mem_pts
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
open Formalism.IndefR.Mult (DSModel dualPar parA parB)
open Formalism.MainNotions.SchurIrreducible (AdmGK ARi ARiiiUp ARiiiDown ARiiiLine DiscreteSeriesBlattner admQ5)
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaSourceAction hiding Mat
open GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix (SignCompat plainMat barMat)
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (fockIp)
open GlobalTheory.Chain (signed)
open GlobalTheory.Chain.RealIt (LPol locS locT IsPolyIso)
open MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ArchRec
noncomputable section
open GlobalTheory GlobalTheory.ArchRec GlobalTheory.ArchRec.IoHarmPf
open GlobalTheory.Mem.RealTranslate GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom
open scoped ComplexOrder
open Formalism.MainNotions.StandardLattice (infMat)
namespace GlobalTheory.ArchRec.IoHarmPf
theorem _root_.solution (D : D7) : IoHarm D := by
  classical
  rintro i M M' ψ θ χS χT ω hθ hω hχ c hc hpr BV f hf io hio
  have hrk : (Wc D i).rank = D.R.r := D.sp.W_rank _ (Nat.le_add_left _ _) i.2
  have hpq : ∀ τ, ((Wc D i).sig (tauE D τ)).1 + ((Wc D i).sig (tauE D τ)).2 = (Wc D i).rank :=
    fun τ => GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicLowestType.pW_add_qW i τ
  have hord : ∀ τ a, M'.ε τ a = decide ((a : ℕ) < ((Wc D i).sig (tauE D τ)).1) := fun τ a =>
    (GlobalTheory.HolDict.isEnum_holPar_kapW (D.hc τ) hrk (hpq τ) (M'.enum τ) a).2
  obtain ⟨hLS, hLI⟩ := GlobalTheory.HolLowOnce.lowSm_and_lowIrr D _ _ M' fun τ =>
    GlobalTheory.LowSmooth.shape_at M' τ (D.hc τ) hrk (hpq τ) rfl
  have hBS : ∀ τ, (BV τ)ᴴ * gramAt D (Vc D i) τ * BV τ = 1 := fun τ => adapted_one (hf τ).onS
  have hBu : ∀ τ, IsUnit (BV τ) := fun τ => IsUnit.of_mul_eq_one_right _ (hBS τ)
  obtain ⟨τ₀⟩ : Nonempty D.what₂.Tau := ⟨D.eTau.symm ⟨1, by simp [Formalism.FrobeniusOrbits.Psi]⟩⟩
  have hth : IsThetaFunO ψ (Vc D i) (Wc D i) f := (hf τ₀).theta
  set pt := pureTensorO ψ θ (Vc D i) (Wc D i) (fun _ => 1) (cart M') BV (onb M') f with hpt_def
  have hptθ : ∀ P, IsThetaFunO ψ (Vc D i) (Wc D i) (pt P) := fun P =>
    GlobalTheory.Chain.InnerSteps.theta_pureTensorO hω.std hθ _ _ _ _ hth P
  have hinj : Function.Injective pt := by
    refine GlobalTheory.FockIndep.pureTensorO_injective D ψ θ _ _ _ M' BV f hω.std hθ (fun τ => ⟨by simp, by simp, ?_⟩)
      (fun τ => ⟨fun _ => 1, fun a => Or.inl ⟨rfl, a.2⟩, by rw [hBS τ]; simp, by simp⟩) hth (hf τ₀).ne
      (fun τ => (hf τ).vac)
    rw [Matrix.mul_one, ← gram_eq (hBu τ) (hBS τ)]
    exact Matrix.PosDef.conjTranspose_mul_self _
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_nonsing_inv_iff).2 (hBu τ)))
  obtain ⟨x₁, x₂, x₃, hx⟩ := wts i (funext fun τ => (GlobalTheory.ThetaFiresProbe.parAt_fixed _ τ).symm) M' hord
  have hact := GlobalTheory.T.weil_maximalCompact_fock_substitution_character D ψ θ (Vc D i) (Wc D i) _ _ ω _ M' BV hω hθ
    (D.sp.V_sig _) (D.sp.W_sig _) hBS _ _ hpq hord _ _ (fun τ => (hχ τ).1)
    (fun τ => (hχ τ).2) x₁ x₂ x₃ (fun τ => (hx τ).1) (fun τ => (hx τ).2.1)
    (fun τ => (hx τ).2.2) f hth (fun τ => (hf τ).vac)
  have hfr : ∀ τ, M'.fr τ * (M'.fr τ)⁻¹ = 1 := fun τ =>
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (M'.fr_unit τ))
  have hc1 : ∀ (V : HSp D) τ, compAt θ τ (Formalism.L2.Theta.mt V 1) = 1 := fun V τ => by
    rw [GlobalTheory.WeilDeriv.compAt_mt_eq_infMat]; exact infMat_one V _
  obtain ⟨hSg, hKg, v₀, w₀, hv₀, hw₀, e₀⟩ := hio
  obtain ⟨d, hd⟩ : ∃ d, (RealDat.Delta (D := D) i).IsHomogeneous d := delta_hom _ _ _ _
  let N := harmSub M' θ ω pt d

  let A := frOne BV hBu hBS
  let B := GlobalTheory.ChainFr.Fr.ofModel M'
  have hAc : A.cart = fun _ => 1 := funext (frOne_cart BV hBu hBS)
  have hAo : A.onb = BV := funext (frOne_onb BV hBu hBS)
  have hptF : GlobalTheory.ChainFr.ptF ψ θ A B f = pt := by
    unfold GlobalTheory.ChainFr.ptF
    rw [hAc, hAo]
    rfl

  have hbase : RealDat.Delta (D := D) i ∈ N := by
    intro τ
    refine ⟨hd, fun X hX hcX => ?_⟩
    have hLF := GlobalTheory.T.lieAction_fockOperators_scalars_trace D (Vc D i) (Wc D i) A B θ ψ χS χT ω f τ (-(D.hc τ).e i) (-(D.hc τ).e i - 1 / 2) hθ hω
      (hχ τ).1 (hχ τ).2 ⟨hth, fun ρ => by rw [congrFun hAc ρ]; exact (hf ρ).vac⟩
    have hss : cart M' τ * cart M' τ = 1 := by
      show (M'.fr τ)⁻¹ * Formalism.REAL.Jm (M'.ε τ) * M'.fr τ * ((M'.fr τ)⁻¹ * Formalism.REAL.Jm (M'.ε τ) * M'.fr τ) = 1
      have h2 : (M'.fr τ)⁻¹ * M'.fr τ = 1 := mul_eq_one_comm.1 (hfr τ)
      calc _ = (M'.fr τ)⁻¹ * (Formalism.REAL.Jm (M'.ε τ) * (M'.fr τ * (M'.fr τ)⁻¹) * Formalism.REAL.Jm (M'.ε τ)) * M'.fr τ := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hfr, Matrix.mul_one, Formalism.REAL.Jm_mul_self, Matrix.mul_one, h2]
    have htr : X.trace = 0 := trace_zero hss hcX
    refine ⟨GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators.fockT τ (A.ε τ) (B.ε τ) (B.fr τ * X * (B.fr τ)⁻¹) (RealDat.Delta (D := D) i) +
      (((-(D.hc τ).e i : ℚ) : ℂ) * X.trace) • RealDat.Delta (D := D) i, fun z => ?_, ?_⟩
    · have := hLF.2 X hX (RealDat.Delta (D := D) i) z
      rw [hptF] at this
      exact this
    · rw [htr, mul_zero, zero_smul, add_zero]
      refine fockT_hom τ _ (fun _ => rfl) _ _ (fun a b hab => offdiag (M'.fr_unit τ) hcX a b hab) _ d hd ?_
      intro a b ha hb
      have ha' : ((Wc D i).sig (tauE D τ)).1 ≤ (a : ℕ) :=
        not_lt.1 (decide_eq_false_iff_not.1 ((hord τ a).symm.trans ha))
      have hb' : (b : ℕ) < ((Wc D i).sig (tauE D τ)).1 := decide_eq_true_iff.1 ((hord τ b).symm.trans hb)
      exact GlobalTheory.MinorHarmonic.laplacian_delta D _ _ (fun τ => ((Wc D i).sig (tauE D τ)).1)
        (fun τ => ((Wc D i).sig (tauE D τ)).2) _ _ (fun τ => (hpq τ).le.trans (hrk.le.trans (r_le_V i))) τ a b ha' hb'

  have hρ : ∀ u ∈ GinfC (Vc D i), ∀ x w, io x w ∈ N → io x (c.ρ u w) ∈ N := by
    intro u hu x w hm
    obtain ⟨-, b⟩ := hact u hu 1 (one_mem _) fun τ => by
      rw [hc1, Matrix.mul_one, hfr]; exact one_mem_K _
    have e : io x (c.ρ u w) = GlobalTheory.JointHarm.fact M'.ε x₁ x₂ x₃
        (fun τ => M'.fr τ * compAt θ τ (Formalism.L2.Theta.mt (Wc D i) 1) * (M'.fr τ)⁻¹)
        (fun τ => (BV τ)⁻¹ * compAt θ τ (Formalism.L2.Theta.mt (Vc D i) u) * BV τ) (io x w) :=
      hinj (by rw [← hSg u hu x w, b])
    rw [e]
    intro τ
    refine ⟨fact_hom _ _ _ _ _ _ _ _ (hm τ).1, fun X hX hcX => move M' hθ hω hptθ (u, 1) _
      (fact_hom _ _ _ _ _ _) b hX hcX (fun t => ?_) (hm τ)⟩
    simp only [Prod.mk_mul_mk, one_mul, mul_one]
  have step1 : ∀ w, io (PiTensorProduct.tprod ℂ v₀) w ∈ N := by
    obtain ⟨-, -, -, -, -, -, -, hd', -⟩ := GlobalTheory.RealLift.exists_real_lift D θ (Vc D i) hθ
    have hst : ∀ g, (N.comap (io (PiTensorProduct.tprod ℂ v₀))).map (c.ρ g) ≤
        N.comap (io (PiTensorProduct.tprod ℂ v₀)) := by
      rintro g _ ⟨x, hx, rfl⟩
      obtain ⟨a, ha, u, hu, rfl⟩ := hd' g
      show io (PiTensorProduct.tprod ℂ v₀) (c.ρ (a * u) x) ∈ N
      rw [map_mul, hc.1 a ha, one_mul]
      exact hρ u hu _ x hx
    intro w
    refine (((hc.2.2.2.2 _ hst).resolve_left fun h0 => ?_).ge Submodule.mem_top :
      w ∈ N.comap (io (PiTensorProduct.tprod ℂ v₀)))
    have hm : w₀ ∈ N.comap (io (PiTensorProduct.tprod ℂ v₀)) := by
      show io (PiTensorProduct.tprod ℂ v₀) w₀ ∈ N
      rw [e₀]
      exact hbase
    rw [h0, Submodule.mem_bot] at hm
    rw [hm, norm_zero] at hw₀
    exact zero_ne_one hw₀

  have hall : ∀ w (v : ∀ ρ, lowT M' ρ), io (PiTensorProduct.tprod ℂ v) w ∈ N := by
    intro w
    let Bf : MultilinearMap ℂ (fun τ => lowT M' τ) (PolF D (Wc D i).rank (Vc D i).rank) :=
      (io.flip w).compMultilinearMap (PiTensorProduct.tprod ℂ)
    have hK' : ∀ τ, ∀ k ∈ Formalism.REAL.Kset (M'.ε τ), ∀ (v : ∀ ρ, lowT M' ρ) (u : lowT M' τ),
        ((u : M'.sm τ) : M'.H τ) = M'.σ τ k ((v τ : M'.sm τ) : M'.H τ) → Bf v ∈ N →
          Bf (Function.update v τ u) ∈ N := by
      intro τ k hk v u hu hm
      have hU := GlobalTheory.DefLift.LowerKill.frame_mem_UH M' τ hk
      have hs := atTau_spec hθ (Wc D i) τ hU
      set h := atTau θ (Wc D i) τ ((M'.fr τ)⁻¹ * k * M'.fr τ) with hh_def
      have hh : IsRealPt θ h := isRealPt_atTau hθ τ hU
      have hcomp : ∀ ρ, M'.fr ρ * compAt θ ρ (Formalism.L2.Theta.mt (Wc D i) h) * (M'.fr ρ)⁻¹ ∈
          Formalism.REAL.Kset (M'.ε ρ) := fun ρ => by
        rw [GlobalTheory.WeilDeriv.compAt_mt_eq_infMat]
        by_cases hρ : ρ = τ
        · subst hρ
          rw [hs.2.1]
          have : M'.fr ρ * ((M'.fr ρ)⁻¹ * k * M'.fr ρ) * (M'.fr ρ)⁻¹ = k := by
            calc _ = (M'.fr ρ * (M'.fr ρ)⁻¹) * k * (M'.fr ρ * (M'.fr ρ)⁻¹) := by simp only [Matrix.mul_assoc]
              _ = k := by rw [hfr, Matrix.one_mul, Matrix.mul_one]
          rw [this]
          exact hk
        · rw [hs.2.2 ρ hρ, Matrix.mul_one, hfr]
          exact one_mem_K _
      obtain ⟨-, b⟩ := hact 1 (one_mem _) h hs.1 hcomp
      have e : io (PiTensorProduct.tprod ℂ (Function.update v τ u)) w = GlobalTheory.JointHarm.fact M'.ε x₁ x₂ x₃
          (fun ρ => M'.fr ρ * compAt θ ρ (Formalism.L2.Theta.mt (Wc D i) h) * (M'.fr ρ)⁻¹)
          (fun ρ => (BV ρ)⁻¹ * compAt θ ρ (Formalism.L2.Theta.mt (Vc D i) 1) * BV ρ) (io (PiTensorProduct.tprod ℂ v) w) :=
        hinj (by rw [← hKg τ k hk v u hu w, b])
      show io (PiTensorProduct.tprod ℂ (Function.update v τ u)) w ∈ N
      rw [e]
      have hm' : io (PiTensorProduct.tprod ℂ v) w ∈ N := hm
      intro ρ
      refine ⟨fact_hom _ _ _ _ _ _ _ _ (hm' ρ).1, fun X hX hcX => move M' hθ hω hptθ (1, h) _
        (fact_hom _ _ _ _ _ _) b (adAt_mem hh hX) ?_ (fun t => ?_) (hm' ρ)⟩
      · have hcomm : infMat D.sp.cm.sig (Wc D i).gram (θ ρ) h * cart M' ρ =
            cart M' ρ * infMat D.sp.cm.sig (Wc D i).gram (θ ρ) h := by
          by_cases hρ : ρ = τ
          · subst hρ
            rw [hs.2.1]
            show (M'.fr ρ)⁻¹ * k * M'.fr ρ * ((M'.fr ρ)⁻¹ * Formalism.REAL.Jm (M'.ε ρ) * M'.fr ρ) =
              (M'.fr ρ)⁻¹ * Formalism.REAL.Jm (M'.ε ρ) * M'.fr ρ * ((M'.fr ρ)⁻¹ * k * M'.fr ρ)
            have h2 : M'.fr ρ * (M'.fr ρ)⁻¹ = 1 := hfr ρ
            calc _ = (M'.fr ρ)⁻¹ * (k * (M'.fr ρ * (M'.fr ρ)⁻¹) * Formalism.REAL.Jm (M'.ε ρ)) * M'.fr ρ := by
                  simp only [Matrix.mul_assoc]
              _ = (M'.fr ρ)⁻¹ * (Formalism.REAL.Jm (M'.ε ρ) * (M'.fr ρ * (M'.fr ρ)⁻¹) * k) * M'.fr ρ := by
                  rw [h2, Matrix.mul_one, Matrix.mul_one, hk.2]
              _ = _ := by simp only [Matrix.mul_assoc]
          · rw [hs.2.2 ρ hρ, Matrix.one_mul, Matrix.mul_one]
        exact anti_conj (infMat_mul_inv θ (Wc D i) ρ h) hcomm hcX
      · simp only [Prod.mk_mul_mk, one_mul, mul_one]
        rw [oneP_mul hθ hh hX t]
    intro v
    exact GlobalTheory.DefLift.mem_of_translates hLS hLI Bf N v₀ (fun ρ h0 => by
      have := hv₀ ρ
      rw [h0] at this
      simp at this) (step1 w) hK' v
  have hmem : ∀ x w, io x w ∈ N := by
    intro x w
    induction x using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      rw [map_smul, LinearMap.smul_apply]
      exact N.smul_mem r (hall w v)
    | add x y hx hy =>
      rw [map_add, LinearMap.add_apply]
      exact N.add_mem hx hy
  exact ⟨d, fun x w τ => hmem x w τ⟩
end GlobalTheory.ArchRec.IoHarmPf
