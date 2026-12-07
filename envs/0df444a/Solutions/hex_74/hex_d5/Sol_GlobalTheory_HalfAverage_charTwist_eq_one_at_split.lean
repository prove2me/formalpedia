-- Prove2me | solution 1 for GlobalTheory.HalfAverage.charTwist_eq_one_at_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:55:47.514421+00:00
-- url     : https://prove2.me/submissions/d146fb50-62d8-400c-9778-9fe6da3f70c1

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_cf.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_T2SpaceHalfAdelicMatrixAddSubgroup
import Definitions.hex_bd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLeftInverseIsotropicFrameKillingEmbeddingStatement
import Definitions.hex_a1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HalfAdelicHomDecomposeIsotropicMiddleComplementStatement
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionComplementTranslatesLocallyConstStatement
import Definitions.hex_87.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHalfInvariantFormIsotropicAverageNeZeroStatement
import Definitions.hex_8a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPosIntegralHalfAdelicMatrixLeftMulEqStatement
import Definitions.hex_3c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictIsotropicQuotientWittTowerPropertieStatement
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_28.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionWeilDataTwistCharacterTrivialSplitPla
import Theorems.hex_dc.hex_fa.Thm_P2M_GlobalTheory_HalfAverage_mt_mul___6200e2cf163a
import Theorems.hex_8c.hex_84.Thm_P2M_GlobalTheory_HalfAverage_mt_one___da13aefaa264
import Theorems.hex_d1.hex_a5.Thm_GlobalTheory_HalfAverage_res_add
import Theorems.hex_b0.hex_08.Thm_GlobalTheory_HalfAverage_res_smul
import Theorems.hex_65.hex_c6.Thm_GlobalTheory_HalfAverage_res_zero
import Theorems.hex_df.hex_d1.Thm_P2M_GlobalTheory_HalfAverage_heisO_add__18c766be1822
import Theorems.hex_c3.hex_44.Thm_P2M_GlobalTheory_HalfAverage_heisO_zero__8ffa6c12e03a
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_3e.hex_d6.Thm_GlobalTheory_HalfAverage_isHalf_mul
import Theorems.hex_dc.hex_79.Thm_GlobalTheory_HalfAverage_restEmb_add
import Theorems.hex_05.hex_ef.Thm_GlobalTheory_HalfSupport_res_smul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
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
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_ca.hex_46.Thm_GlobalTheory_RealWeil_exists_extend
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_57.hex_e7.Thm_GlobalTheory_SplitScalar_symplO_eq_zero
import Theorems.hex_73.hex_0c.Thm_GlobalTheory_T_exists_halfInvariantForm_isotropicAverage_ne_zero
import Theorems.hex_b6.hex_a7.Thm_GlobalTheory_T_exists_leftInverse_isotropicFrame_killing_embedding
import Theorems.hex_dc.hex_66.Thm_GlobalTheory_T_exists_pos_integral_halfAdelicMatrix_leftMul_eq
import Theorems.hex_65.hex_51.Thm_GlobalTheory_T_halfAdelicHom_decompose_isotropic_middle_complement
import Theorems.hex_7e.hex_ed.Thm_GlobalTheory_T_thetaRestrictIsotropicQuotient_wittTower_properties
import Theorems.hex_68.hex_d8.Thm_GlobalTheory_T_thetaRestriction_complement_translates_locallyConstant
import Theorems.hex_65.hex_28.Thm_GlobalTheory_ThetaClosed_isThetaFunO_heisO_all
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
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
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HalfAverage
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
variable {D : D7}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace GlobalTheory.HalfAverage
theorem _root_.solution : ∀ (D : D7) (V V' W : HSp D) (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (B : Matrix (Fin V.rank) (Fin V'.rank) D.host.E), GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.IsIsoSplit V V' C B → ∀ (ψ : AddChar (AF D.host.F) ℂ) (χS χT χT' : (AE D)ˣ →* Circle) (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (ω' : GA D V' × GA D W →* Module.End ℂ (WO V' W → ℂ)), IsWeilDatumO ψ V W χS χT ω → IsWeilDatumO ψ V' W χS χT' ω' → ∀ (μ : Measure (Mx D W.rank r)) (𝓨 : Set (Mx D W.rank r)), IsCovolOne (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.ratMx D W.rank r) μ 𝓨 → ∀ c : GA D W →* Circle, (∀ h f, IsThetaFunO ψ V W f → GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.res V V' W C B μ 𝓨 (ω (1, h) f) = (c h : ℂ) • ω' (1, h) (GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition.res V V' W C B μ 𝓨 f)) → ∀ e, IsSplitIdem D e → ∀ g, Formalism.L2.Theta.SuppAt e W g → c g = 1 := by
  intro D V V' W r C B hs ψ χS χT χT' ω ω' hω hω' μ 𝓨 hμ c hc e he g hg
  have hψ := hω.std
  obtain ⟨K, hKC, hKB⟩ := GlobalTheory.T.exists_leftInverse_isotropicFrame_killing_embedding D V V' r C B hs
  have hR := (GlobalTheory.T.thetaRestrictIsotropicQuotient_wittTower_properties D V V' W r C B hs ψ hψ μ 𝓨 hμ).1
  obtain ⟨ℓ', hℓ', f₀, hf₀, hA⟩ := GlobalTheory.T.exists_halfInvariantForm_isotropicAverage_ne_zero D ψ hψ V V' W r C B hs μ 𝓨 hμ K hKC hKB e he
  have hth : ∀ {f : WO V W → ℂ}, IsThetaFunO ψ V W f → ∀ u, IsThetaFunO ψ V W (heisO ψ V W u f) :=
    fun hf u => GlobalTheory.ThetaClosed.isThetaFunO_heisO_all hψ hf u
  have hee : cA D (cA D e) * cA D e = 0 := by rw [GlobalTheory.DualPairCheck.cA_cA]; exact he.2.1
  have hadd : ∀ u w : WO V W, IsHalf (cA D e) u → IsHalf (cA D e) w → ∀ f,
      heisO ψ V W (u + w) f = heisO ψ V W u (heisO ψ V W w f) := fun u w hu hw f =>
    GlobalTheory.SplitScalar.heisO_add_of_orth ψ V W (GlobalTheory.SplitScalar.symplO_eq_zero V W hee hu hw) f

  have hint : ∀ f, IsThetaFunO ψ V W f → Integrable (fun t : halfMx (cA D e) W.rank r =>
      ℓ' (res V V' W C B μ 𝓨 (heisO ψ V W (restEmb V W K t) f))) (haarHalf (cA D e) W.rank r) := by
    intro f hf
    obtain ⟨L, Kc, hL, hKc, h0, hloc⟩ := GlobalTheory.T.thetaRestriction_complement_translates_locallyConstant D ψ hψ V V' W r C B hs μ 𝓨 hμ K hKC hKB e he f hf
    refine Continuous.integrable_of_hasCompactSupport ?_
      (HasCompactSupport.intro hKc fun t ht => by rw [h0 t ht, map_zero])
    refine IsLocallyConstant.continuous ?_
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    have hn : {s : halfMx (cA D e) W.rank r | s - t ∈ L} ∈ nhds t := by
      refine IsOpen.mem_nhds (hL.preimage (continuous_id.sub continuous_const)) ?_
      show t - t ∈ L
      rw [sub_self]; exact L.zero_mem
    filter_upwards [hn] with s hs
    have h1 := hloc t (s - t) hs
    rw [show t + (s - t) = s by abel] at h1
    simp only [h1]

  let P : Submodule ℂ (WO V W → ℂ) :=
    { carrier := {f | (∀ (t : halfMx (cA D e) W.rank r) x, IntegrableOn
          (fun y => heisO ψ V W (restEmb V W K t) f (isoPart V W C y + midPart V V' W B x)) 𝓨 μ) ∧
        Integrable (fun t : halfMx (cA D e) W.rank r =>
          ℓ' (res V V' W C B μ 𝓨 (heisO ψ V W (restEmb V W K t) f))) (haarHalf (cA D e) W.rank r)}
      add_mem' := by
        rintro f g ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
        refine ⟨fun t x => ?_, ?_⟩
        · rw [heisO_add']; exact (hf1 t x).add (hg1 t x)
        · refine (hf2.add hg2).congr (Filter.Eventually.of_forall fun t => ?_)
          simp only [Pi.add_apply, heisO_add', res_add (hf1 t) (hg1 t), map_add]
      zero_mem' := by
        refine ⟨fun t x => ?_, ?_⟩
        · rw [heisO_zero']; exact integrableOn_zero
        · simp only [heisO_zero', res_zero, map_zero]; exact integrable_zero _ _ _
      smul_mem' := by
        rintro a f ⟨hf1, hf2⟩
        refine ⟨fun t x => ?_, ?_⟩
        · rw [GlobalTheory.SplitScalar.heisO_smul]; exact (hf1 t x).const_mul a
        · refine (hf2.const_mul a).congr (Filter.Eventually.of_forall fun t => ?_)
          simp only [GlobalTheory.SplitScalar.heisO_smul, res_smul, map_smul, smul_eq_mul] }
  have hP : ∀ f, IsThetaFunO ψ V W f → f ∈ P := fun f hf => ⟨fun t x => (hR _ (hth hf _)).1 x, hint f hf⟩
  let ℓ₀ : P →ₗ[ℂ] ℂ :=
    { toFun := fun f => avgForm ψ V V' W C B μ 𝓨 K e ℓ' f.1
      map_add' := by
        rintro ⟨f, hf1, hf2⟩ ⟨g, hg1, hg2⟩
        show avgForm ψ V V' W C B μ 𝓨 K e ℓ' (f + g) = avgForm ψ V V' W C B μ 𝓨 K e ℓ' f + avgForm ψ V V' W C B μ 𝓨 K e ℓ' g
        unfold avgForm
        rw [← integral_add hf2 hg2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [heisO_add', res_add (hf1 t) (hg1 t), map_add]
      map_smul' := by
        rintro a ⟨f, hf1, hf2⟩
        show avgForm ψ V V' W C B μ 𝓨 K e ℓ' (a • f) = a • avgForm ψ V V' W C B μ 𝓨 K e ℓ' f
        unfold avgForm
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [GlobalTheory.SplitScalar.heisO_smul, res_smul, map_smul, smul_eq_mul] }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend ℓ₀
  have hℓP : ∀ f, f ∈ P → ℓ f = avgForm ψ V V' W C B μ 𝓨 K e ℓ' f := fun f hf =>
    LinearMap.congr_fun hℓ ⟨f, hf⟩

  have hsum : ∀ {p q : WO V W}, IsHalf (cA D e) p → IsHalf (cA D e) q → IsHalf (cA D e) (p + q) :=
    fun hp hq => (halfMx (cA D e) W.rank V.rank).add_mem hp hq
  have hinv : ∀ u : WO V W, (∀ i j, cA D e * u i j = u i j) → ∀ f, IsThetaFunO ψ V W f →
      ℓ (heisO ψ V W u f) = ℓ f := by
    intro u hu f hf
    rw [hℓP _ (hP _ (hth hf u)), hℓP _ (hP f hf)]
    obtain ⟨y, x, t₀, hy, hx, ht₀, rfl⟩ := GlobalTheory.T.halfAdelicHom_decompose_isotropic_middle_complement D V V' W r C B hs K hKC hKB (cA D e) u hu
    unfold avgForm
    let t₀' : halfMx (cA D e) W.rank r := ⟨t₀, ht₀⟩
    have h1 : IsHalf (cA D e) (isoPart V W C y) := isHalf_mul hy _
    have h2 : IsHalf (cA D e) (midPart V V' W B x) := isHalf_mul hx _
    have h3 : IsHalf (cA D e) (restEmb V W K t₀) := isHalf_mul ht₀ _
    have key : ∀ t : halfMx (cA D e) W.rank r,
        ℓ' (res V V' W C B μ 𝓨 (heisO ψ V W (restEmb V W K t)
          (heisO ψ V W (isoPart V W C y + midPart V V' W B x + restEmb V W K t₀) f))) =
        ℓ' (res V V' W C B μ 𝓨 (heisO ψ V W (restEmb V W K ↑(t + t₀')) f)) := by
      intro t
      have h4 : IsHalf (cA D e) (restEmb V W K ↑t) := isHalf_mul t.2 _
      have h5 : IsHalf (cA D e) (restEmb V W K ↑(t + t₀')) := isHalf_mul (t + t₀').2 _
      rw [← hadd _ _ h4 (hsum (hsum h1 h2) h3)]
      have e1 : restEmb V W K ↑t + (isoPart V W C y + midPart V V' W B x + restEmb V W K t₀) =
          isoPart V W C y + (midPart V V' W B x + restEmb V W K ↑(t + t₀')) := by
        rw [show ((t + t₀' : halfMx (cA D e) W.rank r) : Mx D W.rank r) = ↑t + t₀ from rfl, restEmb_add]
        abel
      rw [e1, hadd _ _ h1 (hsum h2 h5), hadd _ _ h2 h5]
      have g1 := hth hf (restEmb V W K ↑(t + t₀'))
      have g2 := hth g1 (midPart V V' W B x)
      rw [(hR _ g2).2.2.2 y, (hR _ g1).2.2.1 x]
      exact hℓ' x hx _ (hR _ g1).2.1
    rw [integral_congr_ae (Filter.Eventually.of_forall key)]
    exact integral_add_right_eq_self (fun t : halfMx (cA D e) W.rank r =>
      ℓ' (res V V' W C B μ 𝓨 (heisO ψ V W (restEmb V W K ↑t) f))) t₀'

  have hmi : mt W g * mt W g⁻¹ = 1 := by rw [← mt_mul'', mul_inv_cancel, mt_one'']
  have him : mt W g⁻¹ * mt W g = 1 := by rw [← mt_mul'', inv_mul_cancel, mt_one'']
  have hdet : IsUnit (mt W g).det := Matrix.isUnit_det_of_right_inverse hmi
  set s : AE D := ((hdet.unit : (AE D)ˣ) : AE D) with hs_def
  set s' : AE D := (((hdet.unit)⁻¹ : (AE D)ˣ) : AE D) with hs'_def
  have hss : s * s' = 1 := hdet.unit.mul_inv
  have hss' : s' * s = 1 := hdet.unit.inv_mul
  have he1 : e * e = e := he.1
  let y : (AE D)ˣ := ⟨e * s + (1 - e), e * s' + (1 - e),
    by linear_combination (s * s' - s - s' + 1) * he1 + e * hss,
    by linear_combination (s' * s - s' - s + 1) * he1 + e * hss'⟩
  have hy : IsDetAt e W g y := by
    show e * s + (1 - e) = e * (mt W g).det + (1 - e)
    rw [hs_def, IsUnit.unit_spec]
  have hV1 : ∀ X : HSp D, SuppAt e X 1 := fun X i j => by
    rw [mt_one'', sub_self]; simp
  have hD1 : ∀ X : HSp D, IsDetAt e X 1 1 := fun X => by
    show (1 : AE D) = e * (mt X 1).det + (1 - e)
    rw [mt_one'', Matrix.det_one]; ring
  obtain ⟨r₁, hr₁, hsp⟩ := hω.om_split e he 1 g (hV1 V) hg 1 y (hD1 V) hy
  obtain ⟨r₂, hr₂, hsp'⟩ := hω'.om_split e he 1 g (hV1 V') hg 1 y (hD1 V') hy
  have E1 := hsp ℓ hinv f₀ hf₀
  obtain ⟨κ, hκ, hscale⟩ := GlobalTheory.T.exists_pos_integral_halfAdelicMatrix_leftMul_eq D (cA D e) W.rank r (mt W g⁻¹) (mt W g) him hmi
  have E2 : ℓ (ω (1, g) f₀) = ((c g : ℂ) * r₂ * splitFacO χS χT' 1 y * κ) * ℓ f₀ := by
    rw [hℓP _ (hP _ (hω.om_pres _ _ hf₀)), hℓP _ (hP _ hf₀)]
    unfold avgForm
    have key2 : ∀ t : halfMx (cA D e) W.rank r,
        ℓ' (res V V' W C B μ 𝓨 (heisO ψ V W (restEmb V W K t) (ω (1, g) f₀))) =
        ((c g : ℂ) * r₂ * splitFacO χS χT' 1 y) *
          ℓ' (res V V' W C B μ 𝓨 (heisO ψ V W (restEmb V W K ↑(leftMul (cA D e) (mt W g⁻¹) t)) f₀)) := by
      intro t
      have hG := hth hf₀ (restEmb V W K ↑(leftMul (cA D e) (mt W g⁻¹) t))
      have hcomm : ω (1, g) (heisO ψ V W (restEmb V W K ↑(leftMul (cA D e) (mt W g⁻¹) t)) f₀) =
          heisO ψ V W (restEmb V W K ↑t) (ω (1, g) f₀) := by
        rw [hω.om_heis 1 g _ f₀ hf₀]
        congr 1
        show HMul.hMul (HMul.hMul (mt W g) (HMul.hMul (HMul.hMul (mt W g⁻¹) (t : Mx D W.rank r)) (K.map (incA D))))
          (mt V 1⁻¹) = HMul.hMul (t : Mx D W.rank r) (K.map (incA D))
        rw [inv_one, mt_one'', Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hmi, Matrix.one_mul]
      rw [← hcomm, hc g _ hG, map_smul, hsp' ℓ' hℓ' _ (hR _ hG).2.1, smul_eq_mul]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall key2), integral_const_mul,
      hscale (fun t => ℓ' (res V V' W C B μ 𝓨 (heisO ψ V W (restEmb V W K ↑t) f₀)))]
    ring

  have hχ : ((χS y : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hL : ℓ f₀ ≠ 0 := by rw [hℓP _ (hP _ hf₀)]; exact hA
  have hsf : ∀ χ' : (AE D)ˣ →* Circle, (splitFacO χS χ' 1 y : ℂ) = (χS y : ℂ) := fun χ' => by
    simp [splitFacO]
  rw [E1, hsf, hsf] at E2
  have h1 : ((r₁ : ℂ) * (χS y : ℂ)) = (c g : ℂ) * r₂ * (χS y : ℂ) * κ := mul_right_cancel₀ hL E2
  have h2 : ((c g : ℂ) * ((r₂ : ℂ) * κ)) * (χS y : ℂ) = (r₁ : ℂ) * (χS y : ℂ) := by linear_combination -h1
  have h3 := mul_right_cancel₀ hχ h2
  have hpos : (0 : ℝ) < r₂ * κ := mul_pos hr₂ hκ
  have h4 : (c g : ℂ) = ((r₁ / (r₂ * κ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, eq_div_iff (by exact_mod_cast hpos.ne'), h3]
  have hn : ‖(c g : ℂ)‖ = 1 := by
    first | exact Circle.norm_coe (c g) | exact Circle.abs_coe (c g) | exact mem_sphere_zero_iff_norm.1 (c g).2
  rw [h4, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hr₁ hpos)] at hn
  have h5 : (c g : ℂ) = 1 := by rw [h4, hn, Complex.ofReal_one]
  exact Circle.ext (by rw [h5, Circle.coe_one])
end GlobalTheory.HalfAverage
