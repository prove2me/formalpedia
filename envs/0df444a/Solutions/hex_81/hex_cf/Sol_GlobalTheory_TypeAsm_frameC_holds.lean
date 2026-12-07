-- Prove2me | solution 1 for GlobalTheory.TypeAsm.frameC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:36:18.62424+00:00
-- url     : https://prove2.me/submissions/6f8dcd7d-419b-46d7-9204-eb653558928c

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_fb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointGramMinorsAgreeProof
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_86.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesPairingStabilizerBlockDiagonal
import Definitions.hex_af.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SameBlockAppend
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_d8.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsometryHermFrameUnipotentStatement
import Definitions.hex_bc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealMatrixMemBesselUnipotentOfFrameStatement
import Definitions.hex_44.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelLinearMapMatrixExistsStatement
import Definitions.hex_e4.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselModelHyperbolicBasisScaledStatement
import Definitions.hex_7d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DualVectorsNormalFormMemSecondFlagStatement
import Definitions.hex_b8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBlockAntidiagonalScaledPairingMatrixStatement
import Definitions.hex_92.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdaptedNormalFormGivesRealNormalForm
import Theorems.hex_e9.hex_a7.Thm_GlobalTheory_TypeAsm_FramePf_L_ratIso
import Theorems.hex_81.hex_2b.Thm_GlobalTheory_TypeAsm_FramePf_L_nset
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_TypeAsm_FramePf_L_mat
import Theorems.hex_a8.hex_0e.Thm_GlobalTheory_TypeAsm_FramePf_L_frame
import Theorems.hex_9d.hex_da.Thm_GlobalTheory_TypeAsm_FramePf_L_duals
import Theorems.hex_70.hex_21.Thm_GlobalTheory_TypeAsm_FramePf_L_block
import Theorems.hex_ce.hex_ca.Thm_GlobalTheory_TypeAsm_FramePf_herm_eI
import Theorems.hex_1f.hex_b2.Thm_GlobalTheory_TypeAsm_FramePf_uh_mul
import Theorems.hex_28.hex_45.Thm_GlobalTheory_TypeAsm_FramePf_uh_inv
import Theorems.hex_ec.hex_2d.Thm_GlobalTheory_TypeAsm_FramePf_mat_ext_of
import Theorems.hex_c6.hex_aa.Thm_GlobalTheory_TypeAsm_FramePf_span_map_mem
import Theorems.hex_fd.hex_4c.Thm_GlobalTheory_TypeAsm_FramePf_herm_smul_l
import Theorems.hex_82.hex_9f.Thm_GlobalTheory_TypeAsm_FramePf_herm_smul_r
import Theorems.hex_f9.hex_58.Thm_GlobalTheory_TypeAsm_FramePf_herm_uh
import Theorems.hex_2c.hex_3c.Thm_GlobalTheory_TypeAsm_FramePf_entry_eq
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_6d.hex_12.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_smul
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_b9.hex_8d.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_dc.hex_bc.Thm_Formalism_L2_SG_Pf_LatDictZ_Z0_SGA_InJ_add
import Theorems.hex_78.hex_10.Thm_Formalism_L2_SG_Pf_LatDictZ_Z2_IdealLike_add
import Theorems.hex_58.hex_3d.Thm_Formalism_L2_SG_Pf_UnipB_lvk_f
import Theorems.hex_f6.hex_67.Thm_Formalism_L2_SG_Pf_UnipB_lvk_inl
import Theorems.hex_33.hex_aa.Thm_Formalism_L2_SG_Pf_UnipB_lvk_w
import Theorems.hex_14.hex_df.Thm_Formalism_L2_SG_Pf_zTr
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_e0.hex_c6.Thm_Formalism_MainNotions_InterlacingSignCuts_IsPolyG_add
import Theorems.hex_82.hex_76.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_add
import Theorems.hex_8f.hex_a2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_herm
import Theorems.hex_23.hex_d2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_smul
import Theorems.hex_f5.hex_1e.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_add
import Theorems.hex_fb.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_zero
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_da.hex_a8.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_rep
import Theorems.hex_09.hex_11.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_add
import Theorems.hex_75.hex_07.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_zero
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_93.hex_09.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_inv
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_12.hex_e7.Thm_GlobalTheory_DegVol_RealMat_herm_eI
import Theorems.hex_8e.hex_03.Thm_GlobalTheory_DegVol_RealMat_isUnit_det
import Theorems.hex_d8.hex_8b.Thm_GlobalTheory_RatIsoFrame_bl_apply
import Theorems.hex_3c.hex_6f.Thm_GlobalTheory_SgLoc_PtAlg_isUnit_det
import Theorems.hex_d5.hex_37.Thm_GlobalTheory_TypeAsm_GramPf_frq_fvec
import Theorems.hex_5f.hex_73.Thm_GlobalTheory_TypeAsm_GramPf_gamT_act
import Theorems.hex_32.hex_76.Thm_GlobalTheory_TypeAsm_GramPf_gamT_mem
import Theorems.hex_02.hex_c0.Thm_GlobalTheory_TypeAsm_GramPf_phiV_add
import Theorems.hex_04.hex_66.Thm_GlobalTheory_TypeAsm_GramPf_phiV_herm
import Theorems.hex_4e.hex_3c.Thm_GlobalTheory_TypeAsm_GramPf_phiV_smul
import Theorems.hex_50.hex_1b.Thm_GlobalTheory_TypeAsm_GramPf_phiV_span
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_9f.hex_72.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_smul_2b8e29e4d5bc
import Theorems.hex_ef.hex_81.Thm_P2M_GlobalTheory_TypeAsm_GramPf_rdE_pos__97c8621e15c0
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_ff.hex_4e.Thm_PI_NRL_coe_cj
import Theorems.hex_9a.hex_39.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_inv
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_5a.hex_ce.Thm_PI_TermsAtPtFiniteW_IntE_add
import Theorems.hex_e2.hex_5c.Thm_PI_TermsAtPtFiniteW_IntE_zero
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_f
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_inl
attribute [local simp] Formalism.L2.SG.Pf.UnipB.lvk_w
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
attribute [local simp] GlobalTheory.RatIsoFrame.bl_apply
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
attribute [local simp] PI.NRL.coe_cj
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
open scoped Classical
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.L2.SG.KappaOffDiagonal
open GlobalTheory GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open FramePf
set_option maxHeartbeats 4000000
namespace GlobalTheory.TypeAsm
theorem _root_.solution : FrameC := by
  intro D large₂ X Y u C hStd t N hAd
  obtain ⟨-, hG0, hG1⟩ := hAd
  have hherm : ∀ x y : (VS D).V, star ((HV D).B x y) = (HV D).B y x := (HV D).herm
  have hBdef : ∀ x y : (VS D).V, (HV D).B x y = (VS D).hT y x := fun _ _ => rfl
  have hF0e : ∀ a : Fin D.R.rS, (F0 X u).e a.castSucc = X.eX a := fun a => by
    show (lf D (X.Fu u)).fl.fvec a.castSucc = _
    rw [fv_cast]; exact congrFun (X.Fu_e u) a
  have hF0z : (F0 X u).e (Fin.last _) = X.zu u := by
    show (lf D (X.Fu u)).fl.fvec (Fin.last _) = _
    rw [fv_last]; exact X.flagZVector u
  have hFte : ∀ a : Fin D.R.rS, (Ft t).e a.castSucc = t.lin (X.eX a) := fun a => by
    show (frq X t.rep).fl.fvec a.castSucc = _
    rw [GramPf.frq_fvec, fv_cast, X.Fu_e u]
  have hFtz : (Ft t).e (Fin.last _) = t.lin (X.zu u) := by
    show (frq X t.rep).fl.fvec (Fin.last _) = _
    rw [GramPf.frq_fvec, fv_last, X.flagZVector u]
  have hF0Xa : ∀ l : ℕ, (F0 X u).Xa l = Submodule.span D.host.E (X.eX '' {b | b.val < l}) := fun l => by
    unfold Formalism.HermitianLatticeCounting.S6.FlagD.Xa
    rw [show (fun b : Fin D.R.rS => (F0 X u).e b.castSucc) = X.eX from funext hF0e]
  have hFtXa : ∀ l : ℕ, (Ft t).Xa l =
      (Submodule.span D.host.E (X.eX '' {b | b.val < l})).map (t.lin : (VS D).V →ₗ[D.host.E] (VS D).V) := fun l => by
    unfold Formalism.HermitianLatticeCounting.S6.FlagD.Xa
    rw [Submodule.map_span, show (fun b : Fin D.R.rS => (Ft t).e b.castSucc) = t.lin ∘ X.eX from funext hFte,
      Set.image_comp]
    rfl
  have hlinI : ∀ x y, (HV D).B (t.lin x) (t.lin y) = (HV D).B x y := fun x y => t.rep.2.2.1 y x
  have hlinI' : ∀ x y, (HV D).B (t.lin.symm x) (t.lin.symm y) = (HV D).B x y := fun x y => by
    rw [← hlinI, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

  have hc1 : N.c * star N.c = 1 := N.c_norm
  have hc0 : N.c ≠ 0 := fun h => by simp [h] at hc1
  have hsame : ∀ a : Fin D.R.rS, N.j ≤ a.val → N.F'.e a.castSucc = N.c • N.F.e a.castSucc :=
    fun a ha => N.same a.castSucc ha
  have hsamez : N.F'.e (Fin.last _) = N.c • N.F.e (Fin.last _) := N.same (Fin.last _) (by simpa using N.j_le)
  have hXX : ∀ x y : (VS D).V, ∀ a b : D.host.E, (HV D).B (a • x) (b • y) = a * star b * (HV D).B x y := by
    intro x y a b
    rw [LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smulₛₗ, smul_eq_mul, smul_eq_mul, starRingEnd_apply]
    ring
  have hP : (Matrix.of fun a b : Fin N.j => (HV D).B (N.F.e (Fin.castLE N.j_le a).castSucc)
      (N.F'.e (Fin.castLE N.j_le b).castSucc)).det ≠ 0 := by
    have e1 : (Matrix.of fun a b : Fin N.j => (HV D).B (N.F.e (Fin.castLE N.j_le a).castSucc)
        (N.F'.e (Fin.castLE N.j_le b).castSucc)) = N.w.mat * Matrix.diagonal fun b => ((N.sgn b : ℤ) : D.host.E) := by
      refine Matrix.ext fun a b => ?_
      rw [Matrix.mul_diagonal, Matrix.of_apply, ← N.pair a b]
      rfl
    rw [e1, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero (GlobalTheory.SgLoc.PtAlg.isUnit_det N.w).ne_zero (Finset.prod_ne_zero_iff.2 fun b _ => ?_)
    rcases Int.units_eq_one_or (N.sgn b) with h | h <;> simp [h]

  have hBl : ∀ (x y : (VS D).V) (a : D.host.E), (HV D).B (a • x) y = a * (HV D).B x y := fun x y a => by
    have := hXX x y a 1; simpa using this
  have hBr : ∀ (x y : (VS D).V) (b : D.host.E), (HV D).B x (b • y) = star b * (HV D).B x y := fun x y b => by
    have := hXX x y 1 b; simpa using this
  obtain ⟨fN, hfN1, hfN2, hfN3, hfN4, hfN5⟩ := L_duals (HV D) N.j_le (fun a => N.F.e a.castSucc)
    (fun a => N.F'.e a.castSucc) N.ist hP (fun a b => N.F'.iso a b)
    (fun a b ha _ => by
      have := N.F'.iso a b
      rw [hsame a ha, hBl] at this
      exact (mul_eq_zero.1 this).resolve_left hc0)
    (fun a b hb => N.ist_e a b hb) (fun a b ha hb => N.ist_e' a b ha hb) (fun a b ha hb => N.ist_iso a b ha hb)
  have hP' : (Matrix.of fun a b : Fin N.j => (HV D).B (N.F'.e (Fin.castLE N.j_le a).castSucc)
      (N.F.e (Fin.castLE N.j_le b).castSucc)).det ≠ 0 := by
    have e1 : (Matrix.of fun a b : Fin N.j => (HV D).B (N.F'.e (Fin.castLE N.j_le a).castSucc)
        (N.F.e (Fin.castLE N.j_le b).castSucc)) = (Matrix.of fun a b : Fin N.j => (HV D).B (N.F.e (Fin.castLE N.j_le a).castSucc)
        (N.F'.e (Fin.castLE N.j_le b).castSucc))ᴴ := by
      refine Matrix.ext fun a b => ?_
      rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, hherm]
    rw [e1, Matrix.det_conjTranspose]
    exact fun h => hP (star_eq_zero.1 h)
  obtain ⟨fM, hfM1, hfM2, hfM3, hfM4, hfM5⟩ := L_duals (HV D) N.j_le (fun a => N.F'.e a.castSucc)
    (fun a => N.F.e a.castSucc) (fun b => N.c • N.ist b) hP' (fun a b => N.F.iso a b)
    (fun a b ha _ => by
      show (HV D).B (N.F'.e a.castSucc) (N.F.e b.castSucc) = 0
      rw [hsame a ha, hBl, N.F.iso a b, mul_zero])
    (fun a b hb => by
      show (HV D).B (N.F'.e a.castSucc) (N.c • N.ist b) = _
      rw [hBr]
      by_cases ha : N.j ≤ a.val
      · rw [hsame a ha, hBl, N.ist_e a b hb, ← mul_assoc, mul_comm (star N.c), hc1, one_mul]
      · rw [N.ist_e' a b (by omega) hb, mul_zero, if_neg (fun h : a = b => ha (h ▸ hb))])
    (fun a b ha hb => by
      show (HV D).B (N.F.e a.castSucc) (N.c • N.ist b) = 0
      rw [hBr, N.ist_e a b hb, if_neg (fun h => by subst h; omega), mul_zero])
    (fun a b ha hb => by
      show (HV D).B (N.c • N.ist a) (N.c • N.ist b) = 0
      rw [hBl, hBr, N.ist_iso a b ha hb, mul_zero, mul_zero])

  have hspanB : ∀ (S : Set (VS D).V) (z : (VS D).V), (∀ x ∈ S, (HV D).B x z = 0) →
      ∀ y ∈ Submodule.span D.host.E S, (HV D).B y z = 0 := by
    intro S z hS y hy
    induction hy using Submodule.span_induction with
    | mem x hx => exact hS x hx
    | zero => simp
    | add x y _ _ hx hy => rw [LinearMap.map_add, LinearMap.add_apply, hx, hy, add_zero]
    | smul c x _ hx => rw [hBl, hx, mul_zero]
  have hset : ∀ a : Fin D.R.rS, {b : Fin D.R.rS | b < a} = {b | b.val < a.castSucc.val} := fun a => rfl
  have hsetU : {b : Fin D.R.rS | b.val < (Fin.last D.R.rS).val} = Set.univ := by
    ext b; simp [b.isLt]
  have hzz0 : (HV D).B (X.zu u) (X.zu u) ≠ 0 := by
    rw [hBdef, X.zu_norm u]
    exact neg_ne_zero.2 (tu_ne D u)
  have hXef : ∀ a b, (HV D).B (X.eX a) (X.fY b) = if a = b then 1 else 0 := fun a b => by
    rw [← hherm]; show star ((VS D).hT (X.eX a) (X.fY b)) = _
    rw [X.ef]; split_ifs <;> simp
  have hXez : ∀ a, (HV D).B (X.eX a) (X.zu u) = 0 := fun a => by
    rw [← hherm]; show star ((VS D).hT (X.eX a) (X.zu u)) = _
    rw [(X.zu_orth u a).1, star_zero]
  have hXfz : ∀ a, (HV D).B (X.fY a) (X.zu u) = 0 := fun a => by
    rw [← hherm]; show star ((VS D).hT (X.fY a) (X.zu u)) = _
    rw [(X.zu_orth u a).2, star_zero]
  have hiz : ∀ a : Fin D.R.rS, N.j ≤ a.val → (HV D).B (N.F.e (Fin.last _)) (N.ist a) = 0 :=
    fun a ha => N.normalForm_dual_orthogonal_last a ha
  have hfNz : ∀ a, (HV D).B (fN a) (N.F.e (Fin.last _)) = 0 := by
    intro a
    by_cases ha : N.j ≤ a.val
    · rw [hfN1 a ha, ← hherm, hiz a ha, star_zero]
    · refine hspanB _ _ ?_ _ (hfN2 a (by omega))
      rintro _ ⟨b, -, rfl⟩
      have := N.F'.zperp b
      rw [hsamez, hBr] at this
      exact (mul_eq_zero.1 this).resolve_left (star_ne_zero.2 hc0)
  have hfMz : ∀ a, (HV D).B (fM a) (N.F'.e (Fin.last _)) = 0 := by
    intro a
    by_cases ha : N.j ≤ a.val
    · rw [hfM1 a ha, hsamez, hBl, hBr, ← hherm, hiz a ha, star_zero, mul_zero, mul_zero]
    · refine hspanB _ _ ?_ _ (hfM2 a (by omega))
      rintro _ ⟨b, -, rfl⟩
      show (HV D).B (N.F.e b.castSucc) (N.F'.e (Fin.last _)) = 0
      rw [hsamez, hBr, N.F.zperp b, mul_zero]
  obtain ⟨m2, hm2I, hm2e, hm2f, hm2z, hm2l, hm2p, hm2l', hm2p'⟩ := L_ratIso (HV D) X.eX X.fY
    (fun a => N.F.e a.castSucc) fN (X.zu u) (N.F.e (Fin.last _))
    (fun a b => X.ee b a) (fun a b => X.ff b a) hXef hXez hXfz hzz0
    (fun a b => N.F.iso a b) hfN4 hfN3 (fun a => N.F.zperp a) hfNz
    (fun a => by
      have := hG0 a.castSucc
      rw [hF0e, hF0Xa] at this
      rw [hset a]; exact this)
    (by
      have := hG0 (Fin.last _)
      rw [hF0z, hF0Xa, hsetU, Set.image_univ] at this
      exact this)

  have hlowT : ∀ (y w : (VS D).V) (l : ℕ), y - t.lin w ∈ (Ft t).Xa l →
      t.lin.symm y - w ∈ Submodule.span D.host.E (X.eX '' {b | b.val < l}) := by
    intro y w l h
    rw [hFtXa] at h
    obtain ⟨x, hx, hxe⟩ := Submodule.mem_map.1 h
    have e1 : t.lin.symm y - w = x := by
      rw [← t.lin.symm_apply_apply x]
      erw [hxe]
      rw [map_sub, LinearEquiv.symm_apply_apply]
    rw [e1]; exact hx
  obtain ⟨mA, hmAI, hmAe, hmAf, hmAz, hmAl, hmAp, hmAl', hmAp'⟩ := L_ratIso (HV D) X.eX X.fY
    (fun a => t.lin.symm (N.F'.e a.castSucc)) (fun a => t.lin.symm (fM a)) (X.zu u) (t.lin.symm (N.F'.e (Fin.last _)))
    (fun a b => X.ee b a) (fun a b => X.ff b a) hXef hXez hXfz hzz0
    (fun a b => by rw [hlinI']; exact N.F'.iso a b) (fun a b => by rw [hlinI']; exact hfM4 a b)
    (fun a b => by rw [hlinI']; exact hfM3 a b) (fun a => by rw [hlinI']; exact N.F'.zperp a)
    (fun a => by rw [hlinI']; exact hfMz a)
    (fun a => by
      have := hG1 a.castSucc
      rw [hFte] at this
      rw [hset a]; exact hlowT _ _ _ this)
    (by
      have := hlowT _ _ _ (hFtz ▸ hG1 (Fin.last _))
      rw [hsetU, Set.image_univ] at this
      exact this)

  obtain ⟨β, hβm, hβj, hβB⟩ := L_block N.j_le N.w
  have hmat := L_mat D X C
  choose nOf hnOf using hmat
  have hρ : 0 < 2 * D.host.v := by
    have := GramPf.rdE_pos' D
    simp only [Formalism.BasicNotions.Host.v]; linarith
  refine ⟨β, fun τ => nOf τ mA.symm.toLinearMap,
    fun τ => nOf τ mA.toLinearMap * nOf τ t.lin.symm.toLinearMap * nOf τ m2.symm.toLinearMap,
    fun τ => nOf τ m2.toLinearMap, fun τ => ?_⟩
  have hR : GlobalTheory.DegVol.IsReal (HV D) D.R.k D.R.rS (embS D τ) (phiV C τ) :=
    ⟨GramPf.phiV_add C τ, GramPf.phiV_smul C τ, GramPf.phiV_herm C τ, GramPf.phiV_span C τ⟩
  have hρa : ∀ a : Fin D.R.rS, ((((2 * D.host.v) ^ (D.R.rS - a.val) : ℝ)) : ℂ) ≠ 0 := fun a => by
    exact_mod_cast (pow_pos hρ _).ne'
  have hρa' : ∀ a : Fin D.R.rS, (((((2 * D.host.v) ^ (D.R.rS - a.val))⁻¹ : ℝ)) : ℂ) ≠ 0 := fun a => by
    exact_mod_cast (inv_pos.2 (pow_pos hρ _)).ne'
  have hNs : ∀ m : (VS D).V ≃ₗ[D.host.E] (VS D).V, (∀ x y, (HV D).B (m x) (m y) = (HV D).B x y) →
      (∀ a, m (X.eX a) - X.eX a ∈ Submodule.span D.host.E (X.eX '' {b | b < a})) →
      (∀ y, (∀ a, (HV D).B (X.eX a) y = 0) → m y - y ∈ Submodule.span D.host.E (Set.range X.eX)) →
      nOf τ m.toLinearMap ∈ Formalism.QuantumDeterminants.Nset D.R.k D.R.rS := fun m hI hl hp =>
    L_nset (HV D) (embS D τ) (phiV C τ) hR X.eX X.fY _ _ hρa hρa' (fun a => (L_frame D X C τ a).1)
      (fun a => (L_frame D X C τ a).2) hXef m.toLinearMap hI hl hp _ (hnOf τ _)
  have hsymI : ∀ m : (VS D).V ≃ₗ[D.host.E] (VS D).V, (∀ x y, (HV D).B (m x) (m y) = (HV D).B x y) →
      ∀ x y, (HV D).B (m.symm x) (m.symm y) = (HV D).B x y := fun m hI x y => by
    rw [← hI, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  have hN2 := hNs m2 hm2I hm2l hm2p
  have hN2' := hNs m2.symm (hsymI m2 hm2I) hm2l' hm2p'
  have hN1 := hNs mA.symm (hsymI mA hmAI) hmAl' hmAp'
  have hN1' := hNs mA hmAI hmAl hmAp
  have hinv : ∀ m : (VS D).V ≃ₗ[D.host.E] (VS D).V,
      nOf τ m.toLinearMap * nOf τ m.symm.toLinearMap = 1 ∧ nOf τ m.symm.toLinearMap * nOf τ m.toLinearMap = 1 := by
    intro m
    constructor
    · refine mat_ext_of (phiV C τ) (GramPf.phiV_span C τ) _ _ fun y => ?_
      rw [← Matrix.mulVec_mulVec, hnOf, hnOf, Matrix.one_mulVec]
      simp
    · refine mat_ext_of (phiV C τ) (GramPf.phiV_span C τ) _ _ fun y => ?_
      rw [← Matrix.mulVec_mulVec, hnOf, hnOf, Matrix.one_mulVec]
      simp
  have hγ1 : gamT C t τ * nOf τ t.lin.symm.toLinearMap = 1 := by
    refine mat_ext_of (phiV C τ) (GramPf.phiV_span C τ) _ _ fun y => ?_
    rw [← Matrix.mulVec_mulVec, hnOf, GramPf.gamT_act, Matrix.one_mulVec]
    simp
  have hγ2 : nOf τ t.lin.symm.toLinearMap * gamT C t τ = 1 := by
    refine mat_ext_of (phiV C τ) (GramPf.phiV_span C τ) _ _ fun y => ?_
    rw [← Matrix.mulVec_mulVec, GramPf.gamT_act, hnOf, Matrix.one_mulVec]
    simp

  have hm2e' : ∀ a, m2 (N.F.e a.castSucc) = X.eX a := hm2e
  have hm2f' : ∀ a, m2 (fN a) = X.fY a := hm2f
  have hmAe' : ∀ a, mA (t.lin.symm (N.F'.e a.castSucc)) = X.eX a := hmAe
  have hmAf' : ∀ a, mA (t.lin.symm (fM a)) = X.fY a := hmAf
  have hΦ : ∀ y, nOf τ m2.toLinearMap *ᵥ phiV C τ y = phiV C τ (m2 y) := fun y => hnOf τ _ y
  have hgΦ : ∀ y, (nOf τ mA.toLinearMap * nOf τ t.lin.symm.toLinearMap * nOf τ m2.symm.toLinearMap) *ᵥ
      (nOf τ m2.toLinearMap *ᵥ phiV C τ y) = phiV C τ (mA (t.lin.symm y)) := fun y => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (nOf τ mA.toLinearMap * nOf τ t.lin.symm.toLinearMap), (hinv m2).2,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, hnOf, hnOf]
    rfl
  refine ⟨hN1, hN2, ?_, ?_⟩
  · rw [Matrix.inv_eq_right_inv hγ1]
    rw [show nOf τ mA.symm.toLinearMap * (nOf τ mA.toLinearMap * nOf τ t.lin.symm.toLinearMap * nOf τ m2.symm.toLinearMap) *
        nOf τ m2.toLinearMap = (nOf τ mA.symm.toLinearMap * nOf τ mA.toLinearMap) * nOf τ t.lin.symm.toLinearMap *
        (nOf τ m2.symm.toLinearMap * nOf τ m2.toLinearMap) by simp only [Matrix.mul_assoc],
      (hinv mA).2, (hinv m2).2, Matrix.one_mul, Matrix.mul_one]

  have hnL : nOf τ t.lin.symm.toLinearMap ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS) :=
    uh_inv (GramPf.gamT_mem C t τ) hγ1
  have hgU : nOf τ mA.toLinearMap * nOf τ t.lin.symm.toLinearMap * nOf τ m2.symm.toLinearMap ∈
      Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS) := uh_mul (uh_mul hN1'.1 hnL) hN2'.1
  have hn2U : nOf τ m2.toLinearMap ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS) := hN2.1
  set g := nOf τ mA.toLinearMap * nOf τ t.lin.symm.toLinearMap * nOf τ m2.symm.toLinearMap with hgdef
  set n2 := nOf τ m2.toLinearMap with hn2def
  have hGi : g * (n2 * gamT C t τ * nOf τ mA.symm.toLinearMap) = 1 := by
    rw [hgdef, show nOf τ mA.toLinearMap * nOf τ t.lin.symm.toLinearMap * nOf τ m2.symm.toLinearMap *
        (n2 * gamT C t τ * nOf τ mA.symm.toLinearMap) = nOf τ mA.toLinearMap * (nOf τ t.lin.symm.toLinearMap *
        ((nOf τ m2.symm.toLinearMap * n2) * gamT C t τ) * nOf τ mA.symm.toLinearMap) by simp only [Matrix.mul_assoc],
      hn2def, (hinv m2).2, Matrix.one_mul, hγ2, Matrix.one_mul, (hinv mA).1]
  have hGinv : g⁻¹ = n2 * gamT C t τ * nOf τ mA.symm.toLinearMap := Matrix.inv_eq_right_inv hGi
  have hGl : g⁻¹ * g = 1 := by rw [hGinv]; exact mul_eq_one_comm.1 hGi
  have hσc : embS D τ N.c * starRingEnd ℂ (embS D τ N.c) = 1 := by
    rw [← Formalism.L2.SG.LoopTerm.embS_star', ← map_mul, hc1, map_one]
  have hσc0 : embS D τ N.c ≠ 0 := fun h => by rw [h, zero_mul] at hσc; exact zero_ne_one hσc
  have hsm : ∀ (c : D.host.E) (y : (VS D).V), n2 *ᵥ phiV C τ (c • y) = embS D τ c • (n2 *ᵥ phiV C τ y) := by
    intro c y; rw [GramPf.phiV_smul, Matrix.mulVec_smul]

  have hA1 : ∀ a : Fin D.R.rS, n2 *ᵥ phiV C τ (N.F.e a.castSucc) =
      (((2 * D.host.v) ^ (D.R.rS - a.val) : ℝ) : ℂ) • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS a) := fun a => by
    rw [hΦ, hm2e']; exact (L_frame D X C τ a).1
  have hA2 : ∀ a : Fin D.R.rS, g *ᵥ (n2 *ᵥ phiV C τ (N.F'.e a.castSucc)) =
      (((2 * D.host.v) ^ (D.R.rS - a.val) : ℝ) : ℂ) • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS a) := fun a => by
    rw [hgΦ, hmAe']; exact (L_frame D X C τ a).1
  have hA3 : ∀ b : Fin D.R.rS, N.j ≤ b.val → n2 *ᵥ phiV C τ (N.ist b) =
      ((((2 * D.host.v) ^ (D.R.rS - b.val))⁻¹ : ℝ) : ℂ) • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.esI D.R.k D.R.rS b) := fun b hb => by
    rw [hΦ, ← hfN1 b hb, hm2f']; exact (L_frame D X C τ b).2
  have hA4 : ∀ b : Fin D.R.rS, N.j ≤ b.val → g *ᵥ (n2 *ᵥ phiV C τ (N.c • N.ist b)) =
      ((((2 * D.host.v) ^ (D.R.rS - b.val))⁻¹ : ℝ) : ℂ) • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.esI D.R.k D.R.rS b) := fun b hb => by
    rw [hgΦ, show N.c • N.ist b = fM b from (hfM1 b hb).symm, hmAf']; exact (L_frame D X C τ b).2
  have hZ1 : n2 *ᵥ phiV C τ (N.F.e (Fin.last _)) = zB X (C.Qi τ) u τ := by rw [hΦ, hm2z]; rfl
  have hZ2 : g *ᵥ (n2 *ᵥ phiV C τ (N.F'.e (Fin.last _))) = zB X (C.Qi τ) u τ := by rw [hgΦ, hmAz]; rfl
  have hXst : ∀ b : Fin D.R.rS, b.val < N.j → phiV C τ (X.fY b) ∈ GlobalTheory.Amp.XstJ D.R.k D.R.rS N.j := fun b hb => by
    rw [(L_frame D X C τ b).2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩)

  have hfun : (fun y => n2 *ᵥ phiV C τ y) = fun y => phiV C τ (m2 y) := funext hΦ
  have hzT := Formalism.L2.SG.Pf.zTr C u τ
  refine ⟨?_, hzT.1, hzT.1, ?_, ⟨(embS D τ N.c)⁻¹, ?_⟩, fun a => ⟨hA1 a, hA2 a⟩, fun b hb => hA3 b hb, hZ1, hZ2⟩
  · rw [hfun]
    refine ⟨fun x y => by beta_reduce; rw [map_add, GramPf.phiV_add],
      fun c x => by beta_reduce; rw [map_smul, GramPf.phiV_smul],
      fun x y => by beta_reduce; rw [GramPf.phiV_herm, hm2I], ?_⟩
    rw [show (Set.range fun y => phiV C τ (m2 y)) = Set.range (phiV C τ) from
      m2.surjective.range_comp (phiV C τ)]
    exact GramPf.phiV_span C τ
  · rw [hzT.2]
    show (0 : ℝ) < ((D.mem u).A.T : ℝ)
    exact_mod_cast (D.mem u).A.T_prime.pos

  have hcancel : ∀ (v : Fin (2 * D.R.rS + D.R.k + 1) → ℂ) (α : ℂ), α ≠ 0 →
      embS D τ N.c • α • (g *ᵥ v) = α • v → g *ᵥ v = (embS D τ N.c)⁻¹ • v := by
    intro v α hα h
    have h3 : (embS D τ N.c * α) • (g *ᵥ v) = α • v := by rw [mul_smul]; exact h
    calc g *ᵥ v = (embS D τ N.c * α)⁻¹ • ((embS D τ N.c * α) • (g *ᵥ v)) := by
          rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero hσc0 hα), one_smul]
      _ = _ := by rw [h3, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hα, mul_one]
  refine ⟨hgU, ?_, ?_, hβm, hβj, fun a ha => ⟨?_, ?_⟩, fun a ha => ⟨?_, ?_⟩, ?_⟩
  · have h1 : (Complex.normSq (embS D τ N.c) : ℂ) = 1 := by rw [← Complex.mul_conj]; exact hσc
    have h2 : Complex.normSq (embS D τ N.c) = 1 := by exact_mod_cast h1
    rw [Complex.normSq_eq_norm_sq] at h2
    rw [norm_inv, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2, inv_one]
  · have h1 := hZ2
    rw [hsamez, hsm, Matrix.mulVec_smul, hZ1] at h1
    calc g *ᵥ zB X (C.Qi τ) u τ = (embS D τ N.c)⁻¹ • (embS D τ N.c • g *ᵥ zB X (C.Qi τ) u τ) := by
          rw [smul_smul, inv_mul_cancel₀ hσc0, one_smul]
      _ = _ := by rw [h1]
  · have hE : Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS a) = ((((2 * D.host.v) ^ (D.R.rS - a.val) : ℝ) : ℂ))⁻¹ •
        (g *ᵥ (n2 *ᵥ phiV C τ (N.F'.e a.castSucc))) := by
      rw [hA2, smul_smul, inv_mul_cancel₀ (hρa a), one_smul]
    rw [hE, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hGl, Matrix.one_mulVec, hΦ]
    refine Submodule.smul_mem _ _ ?_
    exact span_map_mem (embS D τ) (fun y => phiV C τ (m2 y))
      (fun x y => by beta_reduce; rw [map_add, GramPf.phiV_add])
      (fun c x => by beta_reduce; rw [map_smul, GramPf.phiV_smul]) (fN '' {b | b.val < N.j}) _
      (by rintro _ ⟨b, hb, rfl⟩; beta_reduce; rw [hm2f']; exact hXst b hb) _ (hfN5 a ha)
  · have hE : Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS a) = ((((2 * D.host.v) ^ (D.R.rS - a.val) : ℝ) : ℂ))⁻¹ •
        (n2 *ᵥ phiV C τ (N.F.e a.castSucc)) := by
      rw [hA1, smul_smul, inv_mul_cancel₀ (hρa a), one_smul]
    rw [hE, Matrix.mulVec_smul, hgΦ]
    refine Submodule.smul_mem _ _ ?_
    exact span_map_mem (embS D τ) (fun y => phiV C τ (mA (t.lin.symm y)))
      (fun x y => by beta_reduce; rw [map_add, map_add, GramPf.phiV_add])
      (fun c x => by beta_reduce; rw [map_smul, map_smul, GramPf.phiV_smul]) (fM '' {b | b.val < N.j}) _
      (by rintro _ ⟨b, hb, rfl⟩; beta_reduce; rw [hmAf']; exact hXst b hb) _ (hfM5 a ha)
  · refine hcancel _ _ (hρa a) ?_
    have h1 := hA2 a
    rw [hsame a ha, hsm, Matrix.mulVec_smul, hA1, Matrix.mulVec_smul] at h1
    exact h1
  · refine hcancel _ _ (hρa' a) ?_
    have h1 := hA4 a ha
    rw [hsm, Matrix.mulVec_smul, hA3 a ha, Matrix.mulVec_smul] at h1
    exact h1
  · have hM : (GlobalTheory.Amp.Zr D.R.k D.R.rS g).submatrix (Fin.castLE N.j_le) (Fin.castLE N.j_le) =
        Matrix.of fun a b : Fin N.j => ((((2 * D.host.v) ^ (D.R.rS - b.val))⁻¹ *
          ((2 * D.host.v) ^ (D.R.rS - a.val))⁻¹ : ℝ) : ℂ) * embS D τ (N.w.mat b a * ((N.sgn a : ℤ) : D.host.E)) := by
      refine Matrix.ext fun a b => ?_
      rw [Matrix.submatrix_apply, Matrix.of_apply]
      rw [show GlobalTheory.Amp.Zr D.R.k D.R.rS g (Fin.castLE N.j_le a) (Fin.castLE N.j_le b) =
          Formalism.QuantumDeterminants.herm (Formalism.QuantumDeterminants.Hpk D.R.k D.R.rS) (g *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS (Fin.castLE N.j_le b)))
            (Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS (Fin.castLE N.j_le a))) by
        rw [herm_eI, ← entry_eq]; rfl]
      have hEb : Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS (Fin.castLE N.j_le b)) =
          ((((2 * D.host.v) ^ (D.R.rS - (Fin.castLE N.j_le b).val) : ℝ) : ℂ))⁻¹ •
          (n2 *ᵥ phiV C τ (N.F.e (Fin.castLE N.j_le b).castSucc)) := by
        rw [hA1, smul_smul, inv_mul_cancel₀ (hρa _), one_smul]
      have hEa : Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.eI D.R.k D.R.rS (Fin.castLE N.j_le a)) =
          ((((2 * D.host.v) ^ (D.R.rS - (Fin.castLE N.j_le a).val) : ℝ) : ℂ))⁻¹ •
          (g *ᵥ (n2 *ᵥ phiV C τ (N.F'.e (Fin.castLE N.j_le a).castSucc))) := by
        rw [hA2, smul_smul, inv_mul_cancel₀ (hρa _), one_smul]
      rw [hEb, hEa, Matrix.mulVec_smul, herm_smul_l, herm_smul_r, herm_uh hgU, hΦ, hΦ, GramPf.phiV_herm, hm2I,
        show (HV D).B (N.F.e (Fin.castLE N.j_le b).castSucc) (N.F'.e (Fin.castLE N.j_le a).castSucc) =
          N.w.mat b a * ((N.sgn a : ℤ) : D.host.E) from N.pair b a]
      simp only [Fin.coe_castLE, ← Complex.ofReal_inv, Complex.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [hM]
    exact hβB (embS D τ) N.sgn (2 * D.host.v) hρ
end GlobalTheory.TypeAsm
