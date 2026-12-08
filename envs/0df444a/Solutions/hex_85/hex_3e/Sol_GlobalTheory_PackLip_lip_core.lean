-- Prove2me | solution 1 for GlobalTheory.PackLip.lip_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T01:22:40.542116+00:00
-- url     : https://prove2.me/submissions/6860ede0-71dd-47e6-be35-2e485abdafe1

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_16.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_Adapted
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_c2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbLEqEmbOptL
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
import Definitions.hex_31.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DKerHasCompactSupport
import Definitions.hex_9e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVectorMatrixCoeffIntegrable
import Theorems.hex_51.hex_ae.Thm_GlobalTheory_PackLip_integral_translate_le
import Theorems.hex_52.hex_3d.Thm_P2M_GlobalTheory_PackLip_exp_mem__a97402fea2ff
import Theorems.hex_f6.hex_54.Thm_P2M_GlobalTheory_PackLip_rep_mul__15e0aa35383d
import Theorems.hex_75.hex_80.Thm_P2M_GlobalTheory_PackLip_exp_add__4da6dcd64ce2
import Theorems.hex_bb.hex_0d.Thm_GlobalTheory_PackLip_hasDerivAt_coef
import Theorems.hex_2c.hex_99.Thm_GlobalTheory_PackLip_hsn_smul
import Theorems.hex_49.hex_1d.Thm_GlobalTheory_PackLip_eq_zero_of_hsn
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_41.hex_8a.Thm_Formalism_PairingDivisionLocalBalance_GeV_sub
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_05.hex_89.Thm_GlobalTheory_Mass_IsFinProj_surjective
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
import Theorems.hex_ab.hex_83.Thm_GlobalTheory_PackLoc_embH_eq_embOpt
import Theorems.hex_09.hex_28.Thm_GlobalTheory_PackLoc_embL_eq_embOptL
import Theorems.hex_0a.hex_b7.Thm_GlobalTheory_Per_IsFact_smul
import Theorems.hex_9b.hex_99.Thm_GlobalTheory_SepReal_embLaws
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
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


section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.PackLip
section Rep
open Formalism.MainNotions.S GlobalTheory.Ell
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end Rep
private theorem real_smul_mem_lieOf {m : ℕ} {G X : Matrix (Fin m) (Fin m) ℂ} (hX : X ∈ GlobalTheory.Ell.lieOf G) (r : ℝ) :
    r • X ∈ GlobalTheory.Ell.lieOf G := by
  have hX0 : Xᴴ * G + G * X = 0 := hX
  show (r • X)ᴴ * G + G * (r • X) = 0
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX0, smul_zero]
private theorem embOpt_mul' {m N : ℕ} (e : Option (Fin m) ≃ Fin N) (h k : Matrix (Fin m) (Fin m) ℂ) :
    GlobalTheory.PackLoc.embOpt e (h * k) = GlobalTheory.PackLoc.embOpt e h * GlobalTheory.PackLoc.embOpt e k := by
  ext a b
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  rw [Matrix.mul_apply, ← e.sum_comp, Fintype.sum_option]
  cases x <;> cases y <;> simp [GlobalTheory.PackLoc.embOpt, Matrix.mul_apply]
private theorem embOpt_conjTranspose {m N : ℕ} (e : Option (Fin m) ≃ Fin N) (h : Matrix (Fin m) (Fin m) ℂ) :
    (GlobalTheory.PackLoc.embOpt e h)ᴴ = GlobalTheory.PackLoc.embOpt e hᴴ := by
  ext a b
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  cases x <;> cases y <;> simp [GlobalTheory.PackLoc.embOpt, Matrix.conjTranspose_apply]
private theorem Jm_eq_embOpt_Jm {m N : ℕ} (e : Option (Fin m) ≃ Fin N) {ε : Fin N → Bool} {ε' : Fin m → Bool}
    (h0 : ε (e none) = true) (h1 : ∀ i, ε (e (some i)) = ε' i) :
    Formalism.REAL.Jm ε = GlobalTheory.PackLoc.embOpt e (Formalism.REAL.Jm ε') := by
  ext a b
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  cases x <;> cases y <;> simp [GlobalTheory.PackLoc.embOpt, Formalism.REAL.Jm, Matrix.diagonal_apply, h0, h1]
private theorem embOpt_mem_UJset {m N : ℕ} (e : Option (Fin m) ≃ Fin N) {ε : Fin N → Bool} {ε' : Fin m → Bool}
    (h0 : ε (e none) = true) (h1 : ∀ i, ε (e (some i)) = ε' i) {g : Matrix (Fin m) (Fin m) ℂ}
    (hg : g ∈ Formalism.MainNotions.S.UJset ε') : GlobalTheory.PackLoc.embOpt e g ∈ Formalism.MainNotions.S.UJset ε := by
  have hg' : gᴴ * Formalism.REAL.Jm ε' * g = Formalism.REAL.Jm ε' := hg
  show (GlobalTheory.PackLoc.embOpt e g)ᴴ * Formalism.REAL.Jm ε * GlobalTheory.PackLoc.embOpt e g = Formalism.REAL.Jm ε
  rw [Jm_eq_embOpt_Jm e h0 h1, embOpt_conjTranspose, ← embOpt_mul', ← embOpt_mul', hg']
private theorem embOptL_mem_lieOf_Jm {m N : ℕ} (e : Option (Fin m) ≃ Fin N) {ε : Fin N → Bool} {ε' : Fin m → Bool}
    (h0 : ε (e none) = true) (h1 : ∀ i, ε (e (some i)) = ε' i) {X : Matrix (Fin m) (Fin m) ℂ}
    (hX : X ∈ GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε')) : GlobalTheory.PackLoc.embOptL e X ∈ GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε) := by
  have hX' : Xᴴ * Formalism.REAL.Jm ε' + Formalism.REAL.Jm ε' * X = 0 := hX
  show (GlobalTheory.PackLoc.embOptL e X)ᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * GlobalTheory.PackLoc.embOptL e X = 0
  ext a b
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  rcases x with _ | i <;> rcases y with _ | j
  · simp [GlobalTheory.PackLoc.embOptL, Formalism.REAL.Jm, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · simp [GlobalTheory.PackLoc.embOptL, Formalism.REAL.Jm, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · simp [GlobalTheory.PackLoc.embOptL, Formalism.REAL.Jm, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · have hij := congrFun (congrFun hX' i) j
    simp [Formalism.REAL.Jm, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply] at hij
    simpa [GlobalTheory.PackLoc.embOptL, Formalism.REAL.Jm, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.conjTranspose_apply, h1] using hij
private theorem embOpt_exp_smul {m N : ℕ} (e : Option (Fin m) ≃ Fin N) (t : ℝ) (X : Matrix (Fin m) (Fin m) ℂ) :
    GlobalTheory.PackLoc.embOpt e (NormedSpace.exp (t • X)) = NormedSpace.exp (t • GlobalTheory.PackLoc.embOptL e X) := by
  obtain rfl : N = m + 1 := by simpa using (Fintype.card_congr e).symm
  have hL := (GlobalTheory.SepReal.embLaws m e (fun _ => true) (fun _ => true) ⟨rfl, fun _ => rfl⟩).2.2.2.2.2.2.2.1 t X
  rw [← GlobalTheory.PackLoc.embH_eq_embOpt, ← GlobalTheory.PackLoc.embL_eq_embOptL, hL]
private theorem continuous_embOpt {m N : ℕ} (e : Option (Fin m) ≃ Fin N) : Continuous (GlobalTheory.PackLoc.embOpt e) := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  obtain ⟨x, rfl⟩ := e.surjective a
  obtain ⟨y, rfl⟩ := e.surjective b
  cases x <;> cases y <;> simp [GlobalTheory.PackLoc.embOpt] <;>
    first | fun_prop | exact (continuous_apply _).comp (continuous_apply _)
private theorem continuous_exp_real_smul' {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    Continuous fun t : ℝ => NormedSpace.exp (t • X) := by
  have hc : Continuous (NormedSpace.exp : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin m) (Fin m) ℂ) := by
    exact @NormedSpace.exp_continuous (Matrix (Fin m) (Fin m) ℂ) Matrix.linftyOpNormedRing
      Matrix.linftyOpNormedAlgebra (by exact (inferInstance : CompleteSpace (Matrix (Fin m) (Fin m) ℂ)))
  exact hc.comp (continuous_id.smul continuous_const)
end GlobalTheory.PackLip
end
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PackLip
namespace GlobalTheory.PackLip
theorem _root_.solution : ∀ (m N : ℕ) (e : Option (Fin m) ≃ Fin N) (ε : Fin N → Bool) (ε' : Fin m → Bool)
  (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : Matrix (Fin N) (Fin N) ℂ → (H →L[ℂ] H)) (v : H) (K : ℝ),
  Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) π → ε (e none) = true → (∀ i, ε (e (some i)) = ε' i) →
  GlobalTheory.Ell.SmV (GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε)) π v →
  (∀ g ∈ Formalism.MainNotions.S.UJset ε,
    Integrable (fun h => ⟪v, π (g * GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v⟫_ℂ) (Formalism.REAL.muG ε')) →
  (∀ X ∈ GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε'), GlobalTheory.SepReal.hsn X ≤ 1 →
    Integrable (fun h => ⟪GlobalTheory.Ell.dR π (GlobalTheory.PackLoc.embOptL e X) v, π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v⟫_ℂ)
      (Formalism.REAL.muG ε') ∧
    ∫ h, ‖⟪GlobalTheory.Ell.dR π (GlobalTheory.PackLoc.embOptL e X) v, π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v⟫_ℂ‖ ∂(Formalism.REAL.muG ε') ≤ K) →
  ∀ X ∈ GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε'), ∀ s : ℝ,
    Integrable (fun h => ‖⟪v, π (GlobalTheory.PackLoc.embOpt e (NormedSpace.exp (s • X) * Formalism.MainNotions.S.umat h)) v⟫_ℂ -
      ⟪v, π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v⟫_ℂ‖) (Formalism.REAL.muG ε') ∧
    ∫ h, ‖⟪v, π (GlobalTheory.PackLoc.embOpt e (NormedSpace.exp (s • X) * Formalism.MainNotions.S.umat h)) v⟫_ℂ -
      ⟪v, π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v⟫_ℂ‖ ∂(Formalism.REAL.muG ε') ≤ K * |s| * GlobalTheory.SepReal.hsn X := by
  intro m N e ε ε' H _ _ π v K hπ h0 h1 hv hI hK X hX s
  obtain ⟨-, -, hπcont⟩ := id hπ
  have hmem : ∀ g ∈ Formalism.MainNotions.S.UJset ε', GlobalTheory.PackLoc.embOpt e g ∈ Formalism.MainNotions.S.UJset ε :=
    fun g hg => embOpt_mem_UJset e h0 h1 hg
  have hone : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ Formalism.MainNotions.S.UJset ε := by
    show (1 : Matrix (Fin N) (Fin N) ℂ)ᴴ * Formalism.REAL.Jm ε * 1 = Formalism.REAL.Jm ε
    simp
  have hint : Integrable (fun h : Formalism.REAL.UJ ε' =>
      ‖⟪v, π (GlobalTheory.PackLoc.embOpt e (NormedSpace.exp (s • X) * Formalism.MainNotions.S.umat h)) v⟫_ℂ -
        ⟪v, π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v⟫_ℂ‖) (Formalism.REAL.muG ε') := by
    have hA := hI _ (hmem _ (exp_mem' hX s))
    have hB := hI 1 hone
    refine (hA.sub hB).norm.congr (Filter.Eventually.of_forall fun h => ?_)
    simp only [Pi.sub_apply, embOpt_mul', one_mul]
  refine ⟨hint, ?_⟩
  by_cases hX0 : X = 0
  · subst hX0
    simp [GlobalTheory.SepReal.hsn]
  have hpos : 0 < GlobalTheory.SepReal.hsn X :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (fun h => hX0 (eq_zero_of_hsn h.symm))
  set c := GlobalTheory.SepReal.hsn X with hc
  have hX'lie : c⁻¹ • X ∈ GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε') := real_smul_mem_lieOf hX c⁻¹
  have hX'n : GlobalTheory.SepReal.hsn (c⁻¹ • X) = 1 := by
    rw [hsn_smul, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  obtain ⟨hDi, hDb⟩ := hK _ hX'lie hX'n.le
  have hZ : GlobalTheory.PackLoc.embOptL e (c⁻¹ • X) ∈ GlobalTheory.Ell.lieOf (Formalism.REAL.Jm ε) := embOptL_mem_lieOf_Jm e h0 h1 hX'lie
  let u : ℝ → (Matrix (Fin m) (Fin m) ℂ)ˣ := fun t =>
    ⟨NormedSpace.exp (t • c⁻¹ • X), NormedSpace.exp ((-t) • c⁻¹ • X),
      by rw [← exp_add', add_neg_cancel, zero_smul, NormedSpace.exp_zero],
      by rw [← exp_add', neg_add_cancel, zero_smul, NormedSpace.exp_zero]⟩
  let γ : ℝ → Formalism.REAL.UJ ε' := fun t => ⟨u t, exp_mem' hX'lie t⟩
  let f : Formalism.REAL.UJ ε' → ℂ := fun h => ⟪v, π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v⟫_ℂ
  let D : Formalism.REAL.UJ ε' → ℂ := fun h =>
    -⟪GlobalTheory.Ell.dR π (GlobalTheory.PackLoc.embOptL e (c⁻¹ • X)) v, π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v⟫_ℂ
  have hkey : ∀ (t : ℝ) (h : Formalism.REAL.UJ ε'),
      π (GlobalTheory.PackLoc.embOpt e (NormedSpace.exp (t • c⁻¹ • X) * Formalism.MainNotions.S.umat h)) v =
        π (NormedSpace.exp (t • GlobalTheory.PackLoc.embOptL e (c⁻¹ • X))) (π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v) := by
    intro t h
    rw [embOpt_mul', embOpt_exp_smul,
      rep_mul' hπ (exp_mem' hZ t) (hmem _ h.2)]
  have hγ0 : γ 0 = 1 := by
    apply Subtype.ext
    apply Units.ext
    show NormedSpace.exp ((0:ℝ) • c⁻¹ • X) = 1
    rw [zero_smul, NormedSpace.exp_zero]
  have hd : ∀ (h : Formalism.REAL.UJ ε') (t : ℝ), HasDerivAt (fun t => f (γ t * h)) (D (γ t * h)) t := by
    intro h t
    have H1 := hasDerivAt_coef hπ hZ hv (π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v) t
    have e1 : (fun t => f (γ t * h)) = fun r : ℝ =>
        ⟪v, π (NormedSpace.exp (r • GlobalTheory.PackLoc.embOptL e (c⁻¹ • X)))
          (π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v)⟫_ℂ := by
      funext r
      show ⟪v, π (GlobalTheory.PackLoc.embOpt e (NormedSpace.exp (r • c⁻¹ • X) * Formalism.MainNotions.S.umat h)) v⟫_ℂ = _
      rw [hkey]
    have e2 : D (γ t * h) = -⟪GlobalTheory.Ell.dR π (GlobalTheory.PackLoc.embOptL e (c⁻¹ • X)) v,
        π (NormedSpace.exp (t • GlobalTheory.PackLoc.embOptL e (c⁻¹ • X)))
          (π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v)⟫_ℂ := by
      show -⟪_, π (GlobalTheory.PackLoc.embOpt e (NormedSpace.exp (t • c⁻¹ • X) * Formalism.MainNotions.S.umat h)) v⟫_ℂ = _
      rw [hkey]
    rw [e1, e2]
    exact H1
  have hcD : Continuous fun p : ℝ × Formalism.REAL.UJ ε' => D (γ p.1 * p.2) := by
    have hum : Continuous fun h : Formalism.REAL.UJ ε' => Formalism.MainNotions.S.umat h :=
      Units.continuous_val.comp continuous_subtype_val
    have hg : Continuous fun p : ℝ × Formalism.REAL.UJ ε' =>
        GlobalTheory.PackLoc.embOpt e (NormedSpace.exp (p.1 • c⁻¹ • X) * Formalism.MainNotions.S.umat p.2) :=
      (continuous_embOpt e).comp (((continuous_exp_real_smul' (c⁻¹ • X)).comp continuous_fst).mul (hum.comp continuous_snd))
    have hπc : Continuous fun p : ℝ × Formalism.REAL.UJ ε' =>
        π (GlobalTheory.PackLoc.embOpt e (NormedSpace.exp (p.1 • c⁻¹ • X) * Formalism.MainNotions.S.umat p.2)) v :=
      (hπcont v).comp_continuous hg fun p => hmem _ (γ p.1 * p.2).2
    exact (continuous_const.inner hπc).neg
  have hmain := integral_translate_le (Formalism.REAL.muG ε') f D γ hγ0 hDi.neg hcD hd (s * c)
  have hsX : (s * c) • c⁻¹ • X = s • X := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  have hDn : ∫ h, ‖D h‖ ∂(Formalism.REAL.muG ε') ≤ K := by simpa only [D, norm_neg] using hDb
  calc _ = ∫ h, ‖f (γ (s * c) * h) - f h‖ ∂(Formalism.REAL.muG ε') := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
        show _ = ‖⟪v, π (GlobalTheory.PackLoc.embOpt e (NormedSpace.exp ((s * c) • c⁻¹ • X) * Formalism.MainNotions.S.umat h)) v⟫_ℂ -
          ⟪v, π (GlobalTheory.PackLoc.embOpt e (Formalism.MainNotions.S.umat h)) v⟫_ℂ‖
        rw [hsX]
    _ ≤ |s * c| * ∫ h, ‖D h‖ ∂(Formalism.REAL.muG ε') := hmain
    _ ≤ |s * c| * K := mul_le_mul_of_nonneg_left hDn (abs_nonneg _)
    _ = K * |s| * c := by rw [abs_mul, abs_of_pos hpos]; ring
end GlobalTheory.PackLip
