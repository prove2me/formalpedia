-- Prove2me | solution 1 for GlobalTheory.LoopVol.cover_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:00:03.706949+00:00
-- url     : https://prove2.me/submissions/3be40079-04e3-4b81-accc-18e8fcaa60f9

import Mathlib
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_87.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RatCoordCont
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Definitions.hex_2e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingAffine
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_e1.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopBPin
import Definitions.hex_6a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabUMapEqOfRoots
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealBesselSubgroupActsFrameUpperUnitriangularStatement
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalBesselFrameRealPlaceLinearIndependentStatement
import Definitions.hex_f5.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalRootCoordinatesEqFrameMatrixStatement
import Definitions.hex_af.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameMatrixMemUnipotentStabilizerFrameGramStatement
import Definitions.hex_dc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameGramMulEqConjTransposeMulFrameMatricesStatement
import Definitions.hex_b0.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalFrameGramEmbedEqRealFrameGramStatement
import Definitions.hex_19.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPointRationalIsometryActsFrameMatrixStatement
import Definitions.hex_eb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalLinkConjugateMemIntegralRealPointsStatement
import Definitions.hex_de.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegerPointsCoverRealPointsRootCoordinates
import Theorems.hex_75.hex_55.Thm_GlobalTheory_LoopVol_actSgn_mul_self
import Theorems.hex_e5.hex_1a.Thm_GlobalTheory_LoopVol_actSgn_conj_apply
import Theorems.hex_83.hex_9d.Thm_GlobalTheory_LoopVol_act_zhatO_eq
import Theorems.hex_59.hex_fd.Thm_GlobalTheory_LoopVol_act_zhatOM_map
import Theorems.hex_fb.hex_f6.Thm_GlobalTheory_LoopVol_actSgn_conj_ofRoots
import Theorems.hex_73.hex_cc.Thm_GlobalTheory_LoopVol_act_isUpUni_sgn
import Theorems.hex_eb.hex_0a.Thm_GlobalTheory_LoopVol_act_isUpUni_map
import Theorems.hex_dc.hex_85.Thm_GlobalTheory_LoopVol_act_isLoUni_map
import Theorems.hex_3e.hex_86.Thm_GlobalTheory_LoopVol_act_isLoUni_conjTranspose
import Theorems.hex_a8.hex_1d.Thm_GlobalTheory_LoopVol_act_sgn_mem
import Theorems.hex_03.hex_f7.Thm_GlobalTheory_LoopVol_act_eq_ofRoots
import Theorems.hex_ac.hex_e6.Thm_GlobalTheory_LoopVol_act_sign_pow
import Theorems.hex_f4.hex_41.Thm_GlobalTheory_LoopVol_act_neg_one_mp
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
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ee.hex_ac.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_sf
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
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
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_de.hex_4d.Thm_Formalism_L2_SG_LoopTerm_stInf_conj_inv
import Theorems.hex_63.hex_4b.Thm_Formalism_L2_SG_Pf_LoopBPin_roinf_sub_rset
import Theorems.hex_58.hex_3d.Thm_Formalism_L2_SG_Pf_UnipB_lvk_f
import Theorems.hex_f6.hex_67.Thm_Formalism_L2_SG_Pf_UnipB_lvk_inl
import Theorems.hex_33.hex_aa.Thm_Formalism_L2_SG_Pf_UnipB_lvk_w
import Theorems.hex_f4.hex_16.Thm_Formalism_L2_SG_Pf_fvec_mapFlag
import Theorems.hex_d4.hex_9b.Thm_Formalism_L2_SG_Pf_isLoUni_mul
import Theorems.hex_e5.hex_4b.Thm_Formalism_L2_SG_Pf_isUpUni_mul
import Theorems.hex_47.hex_a3.Thm_Formalism_L2_SG_Saturated_fvec_mapFlag
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_3d.hex_10.Thm_GlobalTheory_LoopAct_isMatOn_conj
import Theorems.hex_ac.hex_62.Thm_GlobalTheory_LoopAct_isMatOn_mul
import Theorems.hex_43.hex_0c.Thm_GlobalTheory_LoopAct_isMatOn_unique
import Theorems.hex_88.hex_e7.Thm_GlobalTheory_LoopAct_stabU_inv
import Theorems.hex_e3.hex_80.Thm_GlobalTheory_LoopAct_stabU_map_eq_ofRoots
import Theorems.hex_e1.hex_31.Thm_GlobalTheory_LoopAct_stabU_mul
import Theorems.hex_f2.hex_22.Thm_GlobalTheory_LoopV_Cell_ptMat_det
import Theorems.hex_17.hex_c0.Thm_GlobalTheory_LoopVol_measurePreserving_mul_pi
import Theorems.hex_d4.hex_f3.Thm_GlobalTheory_T_frameGram_mul_eq_conjTranspose_mul_frameMatrices
import Theorems.hex_c1.hex_12.Thm_GlobalTheory_T_frameMatrix_mem_unipotentStabilizer_frameGram
import Theorems.hex_9c.hex_86.Thm_GlobalTheory_T_rationalBesselFrame_realPlace_linearIndependent
import Theorems.hex_99.hex_eb.Thm_GlobalTheory_T_rationalFrameGram_embed_eq_realFrameGram
import Theorems.hex_63.hex_3e.Thm_GlobalTheory_T_rationalLink_conjugate_mem_integralRealPoints
import Theorems.hex_18.hex_66.Thm_GlobalTheory_T_rationalRootCoordinates_eq_frameMatrix
import Theorems.hex_a2.hex_19.Thm_GlobalTheory_T_realBesselSubgroup_acts_frame_upperUnitriangular
import Theorems.hex_13.hex_22.Thm_GlobalTheory_T_realPoint_rationalIsometry_acts_frame_matrix
import Theorems.hex_a1.hex_e6.Thm_GlobalTheory_UpperUnipotentMul_isUpUni_mul
import Theorems.hex_a1.hex_a5.Thm_GlobalTheory_UpperUnipotentProductInertiaEigenvalues_isUpUni_mul
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_27.hex_02.Thm_P2M_Formalism_L2_SG_Pf_Sinf_sinf_inv__c708ce5b059d
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_ff.hex_4e.Thm_PI_NRL_coe_cj
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_bb.hex_19.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_isLoUni_mul
import Theorems.hex_53.hex_0f.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_isUpUni_mul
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
attribute [local simp] PI.QnWCellW.cN_val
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
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Matrix
noncomputable section
open scoped Classical
open MeasureTheory
open GlobalTheory GlobalTheory.LoopVol
open GlobalTheory.LoopAct
namespace GlobalTheory.LoopVol
theorem _root_.solution : ∀ Cg cb Cu cT CT C0 A : ℝ, ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (W : WittDat X) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C' Cl : ℝ), Formalism.MainNotions.S.Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A → ∀ s : TT Y u u', s.relevant → s.G ≠ 0 → ∀ (w : Point D.host.E (D.R.rS + 1)) (γw sf s' : X.B.I.Ginf), s.toTerm.atPt w → Formalism.L2.SG.RealObj.IsPtRep X u u' w γw → sf ∈ X.SinfU u → s' ∈ X.SinfU u' → s.pt.1 = sf * γw * s'⁻¹ → ∀ (L U : Formalism.MainNotions.S.Cnt.GramM D), IsLoUni L → IsUpUni U → ZhatOM (ZhatL (lf D (FlagOfWord W u)) (Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) s.frame)) = L * ptMat w * U → ∀ Ω : Set (D.what₂.Tau → GlobalTheory.LoopV.roots (ptMat w) → ℂ), (∀ c : D.what₂.Tau → GlobalTheory.LoopV.roots (ptMat w) → ℂ, ∃ n ∈ NLam (Formalism.HermitianLatticesTheory.gmap (W.δ u) s.lam) (lf D (FlagOfWord W u)) ∩ NLam (Formalism.HermitianLatticesTheory.gmap (W.δ u) s.lam) (Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) s.frame), ∃ a : Formalism.MainNotions.S.Cnt.GramM D, (∀ j : Fin (D.R.rS + 1), n (frame (Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) s.frame) j) = ∑ i : Fin (D.R.rS + 1), ((-1) ^ (i.val + j.val) * a i j) • frame (Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) s.frame) i) ∧ (fun τ (q : GlobalTheory.LoopV.roots (ptMat w)) => ((U * a * U⁻¹).map (embS D τ) * GlobalTheory.LoopV.ofRoots (GlobalTheory.LoopV.roots (ptMat w)) (c τ) : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ) q.1.1 q.1.2) ∈ Ω) → ∃ T : (D.what₂.Tau → GlobalTheory.LoopV.roots (ptMat w) → ℂ) → (D.what₂.Tau → GlobalTheory.LoopV.roots (ptMat w) → ℂ), MeasureTheory.MeasurePreserving T MeasureTheory.volume MeasureTheory.volume ∧ ∀ r ∈ Formalism.L2.SG.TermOp.Vanish.Rset s, ∃ q ∈ Formalism.L2.SG.TermOp.ROinf s, T (GlobalTheory.LoopVol.ratCoord X u' w γw sf (q * r)) ∈ Ω := by
  intro Cg cb Cu cT CT C0 A D X Y W large₂ u u' C' Cl hH s hrel hG w γw sf s' hat hrep hsf hs' hdec L U hL hU hZ Ω hcov
  set R := GlobalTheory.LoopV.roots (ptMat w) with hR
  have hRlt : ∀ q ∈ R, q.1 < q.2 := by
    intro q hq
    simp only [hR, GlobalTheory.LoopV.roots, Finset.mem_filter] at hq
    exact hq.2.1
  have hs'i : s'⁻¹ ∈ X.SinfU u' := Formalism.L2.SG.Pf.Sinf.sinf_inv' X u' hs'
  have hsfi : sf⁻¹ ∈ X.SinfU u := Formalism.L2.SG.Pf.Sinf.sinf_inv' X u hsf
  choose B hBu hBm using fun τ : D.what₂.Tau => GlobalTheory.T.realBesselSubgroup_acts_frame_upperUnitriangular D X u' s'⁻¹ hs'i (X.pl.symm τ)
  choose Cm hCu hCm using fun τ : D.what₂.Tau => GlobalTheory.T.realBesselSubgroup_acts_frame_upperUnitriangular D X u sf⁻¹ hsfi (X.pl.symm τ)
  have hUi := Formalism.L2.SG.Pf.ZsVolGrp.isUpUni_inv hU
  set sg := actSgn D.R.rS with hsg
  have hss : sg * sg = 1 := actSgn_mul_self _
  have hss' : ∀ M : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ, sg * (sg * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hss, Matrix.one_mul]
  set Uc : D.what₂.Tau → Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ := fun τ => U.map (embS D τ) with hUc
  have hUcu : ∀ τ, IsUpUni (Uc τ) := fun τ => act_isUpUni_map _ hU
  have hBi : ∀ τ, (B τ)⁻¹ * B τ = 1 ∧ B τ * (B τ)⁻¹ = 1 := fun τ => (Formalism.L2.SG.Pf.ZsVolGrp.isUpUni_inv (hBu τ)).2
  have hUci : ∀ τ, (Uc τ)⁻¹ * Uc τ = 1 ∧ Uc τ * (Uc τ)⁻¹ = 1 := fun τ =>
    (Formalism.L2.SG.Pf.ZsVolGrp.isUpUni_inv (hUcu τ)).2
  have hUcinv : ∀ τ, (U⁻¹).map (embS D τ) = (Uc τ)⁻¹ := fun τ => by
    refine (Matrix.inv_eq_left_inv ?_).symm
    simp only [hUc]
    rw [← Matrix.map_mul, hUi.2.1, Matrix.map_one _ (map_zero _) (map_one _)]
  set Xm : D.what₂.Tau → Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ := fun τ => Uc τ * sg * (B τ)⁻¹ with hXm
  have hXinv : ∀ τ, (Xm τ)⁻¹ = B τ * sg * (Uc τ)⁻¹ := fun τ => by
    refine Matrix.inv_eq_right_inv ?_
    calc Xm τ * (B τ * sg * (Uc τ)⁻¹) = Uc τ * (sg * (((B τ)⁻¹ * B τ) * (sg * (Uc τ)⁻¹))) := by
          simp only [hXm, Matrix.mul_assoc]
      _ = 1 := by rw [(hBi τ).1, Matrix.one_mul, hss', (hUci τ).2]

  set T : (D.what₂.Tau → R → ℂ) → (D.what₂.Tau → R → ℂ) :=
    fun c τ q => (Xm τ * GlobalTheory.LoopV.ofRoots R (c τ) * (Xm τ)⁻¹) q.1.1 q.1.2 with hTdef
  refine ⟨T, ?_, ?_⟩
  · set a : D.what₂.Tau → Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ := fun τ => Uc τ * (sg * (B τ)⁻¹ * sg) with ha
    set b : D.what₂.Tau → Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ := fun τ => sg * B τ * sg * (Uc τ)⁻¹ with hb
    have hau : ∀ τ, IsUpUni (a τ) := fun τ => Formalism.L2.SG.Pf.ZsVolGrp.isUpUni_mul (hUcu τ)
      (act_isUpUni_sgn (Formalism.L2.SG.Pf.ZsVolGrp.isUpUni_inv (hBu τ)).1)
    have hbu : ∀ τ, IsUpUni (b τ) := fun τ => Formalism.L2.SG.Pf.ZsVolGrp.isUpUni_mul (act_isUpUni_sgn (hBu τ))
      (Formalism.L2.SG.Pf.ZsVolGrp.isUpUni_inv (hUcu τ)).1
    have hconj : ∀ τ (M : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ),
        Xm τ * M * (Xm τ)⁻¹ = a τ * (sg * M * sg) * b τ := fun τ M => by
      rw [hXinv]
      simp only [hXm, ha, hb, Matrix.mul_assoc, hss']
    have hTc : T = (fun (c : D.what₂.Tau → R → ℂ) τ (q : R) => (a τ * GlobalTheory.LoopV.ofRoots R (c τ) * b τ) q.1.1 q.1.2) ∘
        (fun (c : D.what₂.Tau → R → ℂ) τ => (fun (c' : R → ℂ) (q : R) =>
          (-1 : ℂ) ^ (D.R.rS - q.1.1.val + (D.R.rS - q.1.2.val)) * c' q) (c τ)) := by
      funext c τ q
      simp only [hTdef, Function.comp, hconj, hsg, actSgn_conj_ofRoots]
      have hfun : (fun q' : R => (-1 : ℂ) ^ (D.R.rS - q'.1.1.val) * c τ q' * (-1) ^ (D.R.rS - q'.1.2.val)) =
          fun q' : R => (-1 : ℂ) ^ (D.R.rS - q'.1.1.val + (D.R.rS - q'.1.2.val)) * c τ q' := by
        funext q'
        rw [pow_add]
        ring
      rw [hfun]
    rw [hTc]
    refine (GlobalTheory.LoopVol.measurePreserving_mul_pi R hRlt a b hau hbu).comp ?_
    exact volume_preserving_pi fun _ => volume_preserving_pi fun q => act_neg_one_mp _
  · intro r hr
    have hstr := Formalism.L2.SG.LoopTerm.stInf_conj_inv hsf hs' hdec hr
    have hyr : γw⁻¹ * (sf⁻¹ * r * sf) * γw ∈ X.SinfU u' := fun v => (hstr.2 v).1
    choose Mr hMru hMrm using fun τ : D.what₂.Tau => GlobalTheory.T.realBesselSubgroup_acts_frame_upperUnitriangular D X u' _ hyr (X.pl.symm τ)
    obtain ⟨n, hn, a, ha, hΩ⟩ := hcov (T (GlobalTheory.LoopVol.ratCoord X u' w γw sf r))
    obtain ⟨x, hx, hq⟩ := GlobalTheory.T.rationalLink_conjugate_mem_integralRealPoints D X Y W u u' s n hn
    refine ⟨x.1, hq, ?_⟩
    have hqR := Formalism.L2.SG.Pf.LoopBPin.roinf_sub_rset s hq
    have hstq := Formalism.L2.SG.LoopTerm.stInf_conj_inv hsf hs' hdec hqR
    have hyq : γw⁻¹ * (sf⁻¹ * x.1 * sf) * γw ∈ X.SinfU u' := fun v => (hstq.2 v).1
    set Ar : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) D.host.E :=
      Matrix.of fun i j => (-1) ^ (i.val + j.val) * a i j with hAr
    have hnA : ∀ j, ((W.δ u)⁻¹ * n * W.δ u) (frame s.frame j) = ∑ i, Ar i j • frame s.frame i := by
      intro j
      have e1 : ∀ i, frame (Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) s.frame) i = W.δ u (frame s.frame i) :=
        fun i => by
          show (Formalism.L2.SG.Saturated.mapFlag (W.δ u) (W.isom u) s.frame.fl).fvec i = _
          rw [Formalism.L2.SG.Saturated.fvec_mapFlag]
      have h := ha j
      simp only [e1] at h
      show (W.δ u).symm (n (W.δ u (frame s.frame j))) = _
      rw [h, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearEquiv.symm_apply_apply]
      rfl
    have hum : ∀ (g h : X.B.I.Ginf) v, uMat ((g * h) v) = uMat (g v) * uMat (h v) := by
      intro g h v
      simp [uMat]
    have huinv : ∀ (g : X.B.I.Ginf) v, uMat (g⁻¹ v) * uMat (g v) = 1 := by
      intro g v
      rw [← hum, inv_mul_cancel]
      simp [uMat]
    convert hΩ using 1
    funext τ q
    set v := X.pl.symm τ with hv
    have hplv : X.pl v = τ := X.pl.apply_symm_apply τ
    set Zv := Formalism.L2.SG.RealObj.ZX X u u' 1 γw v with hZv
    have hptC : Formalism.L2.SG.RealObj.ptC X v w = (ptMat w).map (embS D τ) := by
      ext i j
      simp only [Formalism.L2.SG.RealObj.ptC, Matrix.map_apply, X.φ_eq, RingEquiv.apply_symm_apply, hplv]
    have hZs : Zv * sg = (ptMat w).map (embS D τ) := by
      rw [hZv, hsg, ← act_zhatO_eq, hrep v, hptC]
    have hZu : IsUnit Zv.det := by
      have h1 : IsUnit (Zv * sg).det := by
        rw [hZs]
        have h2 := (GlobalTheory.LoopV.Cell.ptMat_det w).map (embS D τ)
        rw [RingHom.map_det] at h2
        exact h2
      rw [Matrix.det_mul] at h1
      exact isUnit_of_mul_isUnit_left h1
    have hMrs : Mr τ ∈ GlobalTheory.LoopV.stabU Zv := GlobalTheory.T.frameMatrix_mem_unipotentStabilizer_frameGram D X u u' γw _ v (Mr τ) hstr (hMru τ) (hMrm τ) hZu
    obtain ⟨Mq, hMqu, hMqm⟩ := GlobalTheory.T.realBesselSubgroup_acts_frame_upperUnitriangular D X u' _ hyq v
    have hMqs : Mq ∈ GlobalTheory.LoopV.stabU Zv := GlobalTheory.T.frameMatrix_mem_unipotentStabilizer_frameGram D X u u' γw _ v Mq hstq hMqu hMqm hZu

    have hrc : GlobalTheory.LoopV.ofRoots R (GlobalTheory.LoopVol.ratCoord X u' w γw sf r τ) = Mr τ := by
      have e : GlobalTheory.LoopVol.ratCoord X u' w γw sf r τ = fun q' : R => Mr τ q'.1.1 q'.1.2 :=
        funext (GlobalTheory.T.rationalRootCoordinates_eq_frameMatrix D X u' w γw sf r τ (Mr τ) (hMrm τ))
      rw [e]
      exact (act_eq_ofRoots (embS D τ) w hZu hZs hMrs).symm
    have hyqr : γw⁻¹ * (sf⁻¹ * (x.1 * r) * sf) * γw =
        (γw⁻¹ * (sf⁻¹ * x.1 * sf) * γw) * (γw⁻¹ * (sf⁻¹ * r * sf) * γw) := by group
    have hMqrm : IsMatOn (uMat ((γw⁻¹ * (sf⁻¹ * (x.1 * r) * sf) * γw) v)) (Formalism.L2.SG.RealObj.frm X u' 1 v)
        (Mq * Mr τ) := by
      rw [hyqr, hum]
      exact isMatOn_mul hMqm (hMrm τ)
    have hqrc : GlobalTheory.LoopV.ofRoots R (GlobalTheory.LoopVol.ratCoord X u' w γw sf (x.1 * r) τ) = Mq * Mr τ := by
      have e : GlobalTheory.LoopVol.ratCoord X u' w γw sf (x.1 * r) τ = fun q' : R => (Mq * Mr τ) q'.1.1 q'.1.2 :=
        funext (GlobalTheory.T.rationalRootCoordinates_eq_frameMatrix D X u' w γw sf (x.1 * r) τ (Mq * Mr τ) hMqrm)
      rw [e]
      exact (act_eq_ofRoots (embS D τ) w hZu hZs (stabU_mul hZu hMqs hMrs)).symm

    have hAq := GlobalTheory.T.realPoint_rationalIsometry_acts_frame_matrix D X Y u u' s _ x Ar hx hnA v
    rw [hplv] at hAq
    have hc1 := isMatOn_conj hAq (huinv s.pt.1 v)
    have e1 : uMat (s.pt.1⁻¹ v) * uMat (x.1 v) * uMat (s.pt.1 v) =
        uMat ((s' * (γw⁻¹ * (sf⁻¹ * x.1 * sf) * γw) * s'⁻¹) v) := by
      rw [← hum, ← hum]
      congr 2
      rw [hdec]
      group
    rw [e1] at hc1
    have hc2 := isMatOn_mul (hBm τ) hc1
    have hc3 := isMatOn_mul hMqm (hBm τ)
    rw [← hum] at hc2 hc3
    have e2 : s'⁻¹ * (s' * (γw⁻¹ * (sf⁻¹ * x.1 * sf) * γw) * s'⁻¹) = (γw⁻¹ * (sf⁻¹ * x.1 * sf) * γw) * s'⁻¹ := by
      group
    rw [e2] at hc2
    have heq := isMatOn_unique (GlobalTheory.T.rationalBesselFrame_realPlace_linearIndependent D X u' v) hc3 hc2
    have hA' : Ar.map (embS D τ) = sg * a.map (embS D τ) * sg := by
      ext i j
      rw [hsg, actSgn_conj_apply]
      simp only [hAr, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow, map_neg, map_one]
      rw [act_sign_pow D.R.rS i j]
      ring
    have hMq : Mq = B τ * (sg * a.map (embS D τ) * sg) * (B τ)⁻¹ := by
      rw [← hA', ← heq, Matrix.mul_assoc, (hBi τ).2, Matrix.mul_one]

    have hzr := GlobalTheory.T.rationalFrameGram_embed_eq_realFrameGram D X Y W u u' s τ
    have hzm := GlobalTheory.T.frameGram_mul_eq_conjTranspose_mul_frameMatrices D X u u' sf γw s'⁻¹ v (Cm τ) (B τ) (hCm τ) (hBm τ)
    have hkey : (Cm τ)ᴴ * Zv * B τ * sg = L.map (embS D τ) * (Zv * sg) * Uc τ := by
      have h : Matrix.map (ZhatOM (ZhatL (lf D (FlagOfWord W u)) (Formalism.L2.SG.Saturated.mapL (W.δ u) (W.isom u) s.frame)))
          (embS D τ) = Matrix.map (L * ptMat w * U) (embS D τ) := congrArg (fun M => Matrix.map M (embS D τ)) hZ
      rw [act_zhatOM_map, hzr, hdec, hzm, Matrix.map_mul, Matrix.map_mul, ← hZs] at h
      exact h
    set g0 := B τ * (sg * (Uc τ)⁻¹ * sg) with hg0
    have hCl := act_isLoUni_conjTranspose (hCu τ)
    have hCli := Formalism.L2.SG.Pf.ZsVolGrp.isLoUni_inv hCl
    have hZg : Zv * g0 * Zv⁻¹ = ((Cm τ)ᴴ)⁻¹ * L.map (embS D τ) := by
      have h1 : (Cm τ)ᴴ * (Zv * g0) = L.map (embS D τ) * Zv := by
        calc (Cm τ)ᴴ * (Zv * g0) = ((Cm τ)ᴴ * Zv * B τ * sg) * ((Uc τ)⁻¹ * sg) := by
              simp only [hg0, Matrix.mul_assoc]
          _ = L.map (embS D τ) * Zv := by
              rw [hkey]
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (Uc τ) (Uc τ)⁻¹, (hUci τ).2, Matrix.one_mul, hss, Matrix.mul_one]
      have h2 : Zv * g0 = ((Cm τ)ᴴ)⁻¹ * (L.map (embS D τ) * Zv) := by
        rw [← h1, ← Matrix.mul_assoc ((Cm τ)ᴴ)⁻¹, hCli.2.1, Matrix.one_mul]
      rw [h2, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hZu, Matrix.mul_one]
    have hg0s : g0 ∈ GlobalTheory.LoopV.stabU Zv := by
      refine ⟨Formalism.L2.SG.Pf.ZsVolGrp.isUpUni_mul (hBu τ)
        (act_isUpUni_sgn (Formalism.L2.SG.Pf.ZsVolGrp.isUpUni_inv (hUcu τ)).1), ?_⟩
      rw [hZg]
      exact Formalism.L2.SG.Pf.ZsVolGrp.isLoUni_mul hCli.1 (act_isLoUni_map _ hL)
    have hg0i : g0⁻¹ = sg * Uc τ * sg * (B τ)⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      calc g0 * (sg * Uc τ * sg * (B τ)⁻¹) = B τ * (sg * ((Uc τ)⁻¹ * (sg * (sg * (Uc τ * (sg * (B τ)⁻¹)))))) := by
            simp only [hg0, Matrix.mul_assoc]
        _ = 1 := by rw [hss', ← Matrix.mul_assoc (Uc τ)⁻¹, (hUci τ).1, Matrix.one_mul, hss', (hBi τ).2]
    have hXr : Xm τ * Mr τ * (Xm τ)⁻¹ = sg * (g0⁻¹ * Mr τ * g0) * sg := by
      rw [hg0i, hXinv]
      simp only [hXm, hg0, Matrix.mul_assoc, hss', hss, Matrix.mul_one]
    have hXrs : GlobalTheory.LoopV.ofRoots R (T (GlobalTheory.LoopVol.ratCoord X u' w γw sf r) τ) = Xm τ * Mr τ * (Xm τ)⁻¹ := by
      have hm := act_sgn_mem hZu hZs (stabU_mul hZu (stabU_mul hZu (stabU_inv hZu hg0s) hMrs) hg0s)
      have h1 := GlobalTheory.LoopAct.stabU_map_eq_ofRoots (embS D τ) w _ hm
      rw [← hXr] at h1
      rw [h1]
      refine congrArg (GlobalTheory.LoopV.ofRoots R) ?_
      funext q'
      simp only [hTdef]
      rw [hrc]

    rw [hXrs]
    simp only [hTdef]
    have hB1 : ∀ M : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ, (B τ)⁻¹ * (B τ * M) = M := fun M => by
      rw [← Matrix.mul_assoc, (hBi τ).1, Matrix.one_mul]
    have hU1 : ∀ M : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ, (Uc τ)⁻¹ * (Uc τ * M) = M := fun M => by
      rw [← Matrix.mul_assoc, (hUci τ).1, Matrix.one_mul]
    have hfin : ∀ P : Matrix (Fin (D.R.rS + 1)) (Fin (D.R.rS + 1)) ℂ,
        Xm τ * (B τ * (sg * P * sg) * (B τ)⁻¹ * Mr τ) * (B τ * sg * (Uc τ)⁻¹) =
          Uc τ * P * (Uc τ)⁻¹ * (Xm τ * Mr τ * (B τ * sg * (Uc τ)⁻¹)) := fun P => by
      simp only [hXm, Matrix.mul_assoc, hB1, hU1, hss']
    rw [hqrc, Matrix.map_mul, Matrix.map_mul, hUcinv, hMq, hXinv, hfin]
end GlobalTheory.LoopVol
