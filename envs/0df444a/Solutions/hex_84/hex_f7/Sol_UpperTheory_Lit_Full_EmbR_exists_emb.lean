-- Prove2me | solution 1 for UpperTheory.Lit.Full.EmbR.exists_emb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:54:07.47866+00:00
-- url     : https://prove2.me/submissions/bace9d42-f7ba-46ea-818c-1f61b40581b2

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_ce.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LanglandsDistinctCuspidalPairEmbedding
import Definitions.hex_1d.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalMultiplicityProductZero
import Definitions.hex_19.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsEmbeddingParIndOfJacquetNontrivial
import Definitions.hex_71.hex_22.Def_GroundTheory_AutomorphicForms_CuspidalSplittingIsotypic
import Definitions.hex_01.hex_49.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ExistsNeOfNeBot
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_80.hex_3f.Thm_GlobalTheory_CompanionTheory_CuspNotInd_isSupercuspidal_of_isCuspidal
import Theorems.hex_b8.hex_1f.Thm_GlobalTheory_CuspCoef_isSupercuspidal_of_isCuspidal
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e8.hex_2c.Thm_GlobalTheory_CuspRep_ParLaws_isSubquotient_comp
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_58.hex_1d.Thm_GlobalTheory_CuspSupportExist_L_tens
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_DefU_AU_hasWt_mk
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_c5.hex_87.Thm_GlobalTheory_EmptyFirstBlock_trueEquiv_apply
import Theorems.hex_e7.hex_fb.Thm_GlobalTheory_ExtTensorIrr_piTensor_isIrreducible
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_6b.hex_9c.Thm_GlobalTheory_JHMult_jhMult_exact
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_58.hex_2a.Thm_GlobalTheory_JHMult_subComap_mono
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_88.hex_03.Thm_GlobalTheory_LocGL_IrrGL_of_eq_of
import Theorems.hex_b7.hex_ae.Thm_GlobalTheory_LocGL_SupportRing_pc_zero
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_LocGL_SupportUnique_isSubquotient_comp
import Theorems.hex_a7.hex_2e.Thm_GlobalTheory_LocGL_SupportUnique_isSubquotient_factor
import Theorems.hex_12.hex_67.Thm_GlobalTheory_LocGL_SupportUnique_nonempty_equiv_of_isSubquotient
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_LocGL_exists_smooth_hasCentralChar
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_dc.hex_72.Thm_GlobalTheory_OneBlockCell_val_valEquiv
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dd.hex_8d.Thm_GlobalTheory_SmGL_isSmooth_comp
import Theorems.hex_06.hex_77.Thm_GlobalTheory_SmGL_isSmooth_jac
import Theorems.hex_49.hex_7c.Thm_GlobalTheory_ThetaGL_DualPair_ev_tmul
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_d4.hex_ee.Thm_GlobalTheory_injective_of_jacquet_surjective
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_23.hex_00.Thm_GroundTheory_Automorphic_HasFiniteLength_wellFoundedLT
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_16.hex_ec.Thm_GroundTheory_Automorphic_Parabolic_isCompl_isotypicPart_isotypicKernel
import Theorems.hex_19.hex_dd.Thm_GroundTheory_Automorphic_Parabolic_isotypicKernel_stable
import Theorems.hex_82.hex_9d.Thm_GroundTheory_Automorphic_Parabolic_mem_isotypicKernel
import Theorems.hex_f4.hex_b7.Thm_GroundTheory_Automorphic_Parabolic_not_surjective_of_le_isotypicKernel
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_5b.hex_2c.Thm_GroundTheory_Automorphic_hasFiniteLength_of_isIrreducible
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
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
import Theorems.hex_31.hex_e5.Thm_P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
import Theorems.hex_f5.hex_82.Thm_P2M_Formalism_L2_NC_HC_mul___082d14869b16
import Theorems.hex_c9.hex_1f.Thm_P2M_Formalism_L2_NC_HC_one___541991261b81
import Theorems.hex_7c.hex_33.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_piTensor_scalar_2c75ff3a556f
import Theorems.hex_4a.hex_cc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_isSubquotient_comp_mulSingle_5905a5d11ccd
import Theorems.hex_81.hex_de.Thm_P2M_GlobalTheory_SmGL_SmRep_ofIrr___feab9a937e76
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.IndefR.NX.coe_sqrtO
attribute [local simp] Formalism.IndefR.NX.mulC_ofAdd
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.DefU.AU.hasWt_mk
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.EmptyFirstBlock.trueEquiv_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.SupportRing.pc_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.OneBlockCell.val_valEquiv
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.ThetaGL.DualPair.ev_tmul
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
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
attribute [local simp] P2M_Formalism_L2_NC_HC_inv___db7a40f75b03
attribute [local simp] P2M_Formalism_L2_NC_HC_mul___082d14869b16
attribute [local simp] P2M_Formalism_L2_NC_HC_one___541991261b81
attribute [local simp] P2M_GlobalTheory_SmGL_SmRep_ofIrr___feab9a937e76
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


section
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
namespace UpperTheory.Lit.Full.EmbR
section Abstract
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
private theorem quoMap_surj (ν : Representation ℂ G V) (X : Subrepresentation ν) :
    Function.Surjective (quoMap ν X) := Submodule.mkQ_surjective _
private theorem quoMap_eq_zero (ν : Representation ℂ G V) (X : Subrepresentation ν) (v : V) :
    quoMap ν X v = 0 ↔ v ∈ X.toSubmodule := Submodule.Quotient.mk_eq_zero _
private theorem exists_ne_of_ne_bot {ν : Representation ℂ G V} {X : Subrepresentation ν} (h : X ≠ ⊥) :
    ∃ v ∈ X.toSubmodule, v ≠ 0 :=
  (Submodule.ne_bot_iff _).1 fun e => h (Subrepresentation.toSubmodule_injective e)
private theorem quoMap_not_inj {ν : Representation ℂ G V} {X : Subrepresentation ν} (h : X ≠ ⊥) :
    ¬ Function.Injective (quoMap ν X) := fun hi => by
  obtain ⟨v, hv, h0⟩ := exists_ne_of_ne_bot h
  exact h0 ((injective_iff_map_eq_zero _).1 hi v ((quoMap_eq_zero ν X v).2 hv))
private theorem irr_of_atom {ν : Representation ℂ G V} {X : Subrepresentation ν} (h : IsAtom X) :
    X.toRepresentation.IsIrreducible := by
  obtain ⟨v, hv, h0⟩ := exists_ne_of_ne_bot h.1
  haveI : Nontrivial (Subrepresentation X.toRepresentation) := ⟨⊥, ⊤, fun e => by
    have h1 : (⟨v, hv⟩ : X.toSubmodule) ∈ (⊥ : Subrepresentation X.toRepresentation).toSubmodule := e ▸ trivial
    exact h0 (congrArg Subtype.val (show (⟨v, hv⟩ : X.toSubmodule) = 0 from h1))⟩
  refine ⟨fun S => ?_⟩
  let T : Subrepresentation ν := ⟨S.toSubmodule.map X.toSubmodule.subtype, by
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨X.toRepresentation g w, S.apply_mem_toSubmodule g hw, rfl⟩⟩
  have hT : T ≤ X := by
    rintro _ ⟨w, -, rfl⟩
    exact w.2
  rcases h.le_iff.1 hT with e | e
  · refine Or.inl (le_bot_iff.1 fun w hw => ?_)
    have h1 : (w : V) ∈ T.toSubmodule := ⟨w, hw, rfl⟩
    rw [e] at h1
    exact Subtype.ext h1
  · refine Or.inr (top_le_iff.1 fun w _ => ?_)
    obtain ⟨u, hu, h1⟩ : (w : V) ∈ T.toSubmodule := by rw [e]; exact w.2
    rwa [← Subtype.ext h1]
private theorem scalar_of_subquot {σ : Representation ℂ G W} {ν : Representation ℂ G V} (h : IsSubquotient σ ν)
    {g : G} {c : ℂ} (hc : ∀ v, ν g v = c • v) (w : W) : σ g w = c • w := by
  obtain ⟨S, f, hf⟩ := h
  obtain ⟨s, rfl⟩ := hf w
  rw [← f.isIntertwining, ← map_smul]
  exact congrArg f (Subtype.ext (hc s))
private theorem exists_min_quot (ψ : H →* G) (A : Representation ℂ H W) {μ : Representation ℂ G V}
    (hl : HasFiniteLength μ) (hA : IsSubquotient A (μ.comp ψ : Representation ℂ H V)) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (ν : Representation ℂ G U) (q : μ.IntertwiningMap ν),
      Function.Surjective q ∧ IsSubquotient A (ν.comp ψ : Representation ℂ H U) ∧
      ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ G Y) (f : ν.IntertwiningMap τ),
        Function.Surjective f → IsSubquotient A (τ.comp ψ : Representation ℂ H Y) → Function.Injective f := by
  haveI := ((hasFiniteLength_iff_wellFounded μ).1 hl).1
  let P : Subrepresentation μ → Prop := fun K => ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
    (ν : Representation ℂ G U) (q : μ.IntertwiningMap ν), Function.Surjective q ∧
      IsSubquotient A (ν.comp ψ : Representation ℂ H U) ∧ q.ker = K
  obtain ⟨K, ⟨U, _, _, ν, q, hq, hν, rfl⟩, hmax⟩ := exists_maximal_of_wellFoundedGT P
    ⟨_, V, _, _, μ, .id μ, Function.surjective_id, hA, rfl⟩
  refine ⟨U, _, _, ν, q, hq, hν, fun Y _ _ τ f hf hτ => (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
  obtain ⟨v, rfl⟩ := hq u
  have h1 : (f.comp q).ker ≤ q.ker := hmax ⟨Y, _, _, τ, f.comp q, hf.comp hq, hτ, rfl⟩ fun w hw => by
    show f (q w) = 0
    rw [show q w = 0 from hw, map_zero]
  exact h1 (show v ∈ (f.comp q).ker from hu)
private theorem wf_of_surj {μ : Representation ℂ G V} {ν : Representation ℂ G W} (hl : HasFiniteLength μ)
    (q : μ.IntertwiningMap ν) (hq : Function.Surjective q) : WellFoundedLT (Subrepresentation ν) := by
  haveI := ((hasFiniteLength_iff_wellFounded μ).1 hl).2
  refine StrictMono.wellFoundedLT (f := subComap q) fun S T h => lt_of_le_of_ne (subComap_mono q h.le) fun e => ?_
  refine h.not_ge fun w hw => ?_
  obtain ⟨v, rfl⟩ := hq w
  have h1 : v ∈ (subComap q T).toSubmodule := hw
  rw [← e] at h1
  exact h1
section Min
variable {ψ : H →* G} {A : Representation ℂ H W} {ν : Representation ℂ G V} (hAi : A.IsIrreducible)
  (hA : IsSubquotient A (ν.comp ψ : Representation ℂ H V))
  (hmin : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ G Y) (f : ν.IntertwiningMap τ),
    Function.Surjective f → IsSubquotient A (τ.comp ψ : Representation ℂ H Y) → Function.Injective f)
include hAi hA hmin in
private theorem sub_has {X : Subrepresentation ν} (hX : X ≠ ⊥) :
    IsSubquotient A (X.toRepresentation.comp ψ : Representation ℂ H _) := by
  have h := jhMult_exact (σ := A)
    (compMap (⟨X.toSubmodule.subtype, fun _ => rfl⟩ : X.toRepresentation.IntertwiningMap ν) ψ)
    (compMap (quoMap ν X) ψ) hAi Subtype.val_injective (quoMap_surj ν X)
    (fun u => (quoMap_eq_zero ν X _).2 u.2) fun v hv => ⟨⟨v, (quoMap_eq_zero ν X _).1 hv⟩, rfl⟩
  have h2 : jhMult A ((quo ν X).comp ψ : Representation ℂ H _) = 0 := by
    by_contra h3
    exact quoMap_not_inj hX (hmin _ _ _ (quoMap_surj ν X) (jhMult_ne_zero_iff.1 h3))
  rw [h2, add_zero] at h
  exact jhMult_ne_zero_iff.1 (h ▸ jhMult_ne_zero_iff.2 hA)
include hAi hA hmin in
private theorem scalar_all {z : G} (hz : ∀ g, g * z = z * g) {c : ℂ} {v₀ : V} (h0 : v₀ ≠ 0)
    (hv₀ : ν z v₀ = c • v₀) (v : V) : ν z v = c • v := by
  have hzg : ∀ g v, ν z (ν g v) = ν g (ν z v) := fun g v => by
    rw [← Module.End.mul_apply, ← map_mul, ← hz, map_mul, Module.End.mul_apply]
  let T₀ : V →ₗ[ℂ] V := ν z - c • LinearMap.id
  have hT₀ : ∀ v, T₀ v = ν z v - c • v := fun v => rfl
  have hTg : ∀ g v, T₀ (ν g v) = ν g (T₀ v) := fun g v => by rw [hT₀, hT₀, hzg, map_sub, map_smul]
  let R : Subrepresentation ν := ⟨LinearMap.range T₀, by
    rintro g _ ⟨w, rfl⟩
    exact ⟨ν g w, hTg g w⟩⟩
  let T : ν.IntertwiningMap R.toRepresentation :=
    ⟨T₀.rangeRestrict, fun g => LinearMap.ext fun w => Subtype.ext (hTg g w)⟩
  by_cases hR : R = ⊥
  · have h1 : T₀ v ∈ R.toSubmodule := ⟨v, rfl⟩
    rw [hR] at h1
    exact sub_eq_zero.1 h1
  · have hi := hmin _ _ T T₀.surjective_rangeRestrict (sub_has hAi hA hmin hR)
    exact absurd ((injective_iff_map_eq_zero _).1 hi v₀ (Subtype.ext (sub_eq_zero.2 hv₀))) h0
include hAi hmin in
private theorem range_le {X : Subrepresentation ν} (hX : X ≠ ⊥)
    (ι : A.IntertwiningMap (ν.comp ψ : Representation ℂ H V)) (w : W) : ι w ∈ X.toSubmodule := by
  rcases Representation.IsIrreducible.injective_or_eq_zero ((compMap (quoMap ν X) ψ).comp ι) with h | h
  · exact absurd (hmin _ _ _ (quoMap_surj ν X) (.of_injective _ h)) (quoMap_not_inj hX)
  · exact (quoMap_eq_zero ν X _).1 (congrArg (fun F => F w) h)
include hAi hmin in
private theorem map_eq_zero' {X : Subrepresentation ν} (hX : X ≠ ⊥)
    (F : Representation.IntertwiningMap (ν.comp ψ : Representation ℂ H V) A) (hF : ∀ v ∈ X.toSubmodule, F v = 0)
    (v : V) : F v = 0 := by
  let F' : Representation.IntertwiningMap ((quo ν X).comp ψ : Representation ℂ H _) A :=
    ⟨X.toSubmodule.liftQ F.toLinearMap hF, fun h => Submodule.linearMap_qext _ (LinearMap.ext fun u =>
      F.isIntertwining _ _ h u)⟩
  rcases Representation.IsIrreducible.surjective_or_eq_zero F' with h | h
  · exact absurd (hmin _ _ _ (quoMap_surj ν X) (.of_surjective _ h)) (quoMap_not_inj hX)
  · exact congrArg (fun F => F (Submodule.Quotient.mk v)) h
end Min
end Abstract
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open GroundTheory.Automorphic.Parabolic (isotypicPart isotypicKernel) in

private theorem exists_irr_quot {G V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {b : ℕ} (ψ : GL (Fin b) k →* G) (hψ : Continuous ψ)
    (hdec : ∀ g, ∃ (h : GL (Fin b) k) (g' : G), g = ψ h * g' ∧ ∀ x, ψ x * g' = g' * ψ x)
    {A : Representation ℂ (GL (Fin b) k) W} (hAi : A.IsIrreducible) (hAc : IsCuspidal A)
    {μ : Representation ℂ G V} (hs : IsSmooth μ) (hl : HasFiniteLength μ)
    (hA : IsSubquotient A (μ.comp ψ : Representation ℂ _ V))
    (hsc : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (τ : Representation ℂ G Y), τ.IsIrreducible →
      IsSubquotient τ μ → ∀ z ∈ Subgroup.center (GL (Fin b) k), ∃ c : ℂ, ∀ y, τ (ψ z) y = c • y) :
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (ν : Representation ℂ G U) (q : μ.IntertwiningMap ν),
      Function.Surjective q ∧ IsSubquotient A (ν.comp ψ : Representation ℂ _ U) ∧ ν.IsIrreducible := by
  classical
  obtain ⟨U, _, _, ν, q, hq, hν, hmin⟩ := exists_min_quot ψ A hl hA
  refine ⟨U, _, _, ν, q, hq, hν, ?_⟩
  haveI := wf_of_surj hl q hq
  haveI := Model.nontrivial_of_isIrreducible hAi
  have hνs : IsSmooth ν := (IsSubquotient.of_surjective q hq).isSmooth hs
  have hbt : (⊤ : Subrepresentation ν) ≠ ⊥ := by
    intro e
    obtain ⟨S, f, hf⟩ := hν
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨s, rfl⟩ := hf w
    have h1 : (s : U) ∈ (⊤ : Subrepresentation ν).toSubmodule := trivial
    rw [e] at h1
    exact hw (by rw [show s = 0 from Subtype.ext h1, map_zero])
  obtain ⟨X, hX, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Subrepresentation ν)).resolve_left hbt
  have hXμ : IsSubquotient X.toRepresentation μ :=
    (IsSubquotient.of_injective (⟨X.toSubmodule.subtype, fun _ => rfl⟩ : X.toRepresentation.IntertwiningMap ν)
      Subtype.val_injective).trans (.of_surjective q hq)
  have hcen : ∀ z ∈ Subgroup.center (GL (Fin b) k), ∃ c : ℂ, ∀ u, ν (ψ z) u = c • u := by
    intro z hz
    obtain ⟨c, hc⟩ := hsc _ _ (irr_of_atom hX) hXμ z hz
    obtain ⟨v, hv, h0⟩ := exists_ne_of_ne_bot hX.1
    refine ⟨c, scalar_all hAi hν hmin (fun g => ?_) h0 (congrArg Subtype.val (hc ⟨v, hv⟩))⟩
    obtain ⟨h, g', rfl, hg'⟩ := hdec g
    rw [mul_assoc, ← hg', ← mul_assoc, ← map_mul, Subgroup.mem_center_iff.1 hz h, map_mul, mul_assoc]
  choose c hc using hcen
  let ω : GL (Fin b) k → ℂ := fun z => if h : z ∈ Subgroup.center (GL (Fin b) k) then c z h else 0
  have hων : GroundTheory.Automorphic.Parabolic.HasCentralChar (ν.comp ψ : Representation ℂ _ U) ω := fun z hz u => by
    simp only [ω, dif_pos hz]
    exact hc z hz u
  have hωA : GroundTheory.Automorphic.Parabolic.HasCentralChar A ω := fun z hz =>
    scalar_of_subquot hν (hων z hz)
  have hsup := GlobalTheory.CompanionTheory.CuspNotInd.isSupercuspidal_of_isCuspidal hAc
  have hsm : IsSmooth (ν.comp ψ : Representation ℂ _ U) := isSmooth_comp hνs ψ hψ
  haveI := hAi
  have hco := GroundTheory.Automorphic.Parabolic.isCompl_isotypicPart_isotypicKernel hAc.1 hsup hωA hsm hων
  let K : Subrepresentation ν := ⟨isotypicKernel A (ν.comp ψ : Representation ℂ _ U), fun g u hu => by
    obtain ⟨h, g', rfl, hg'⟩ := hdec g
    rw [map_mul, Module.End.mul_apply]
    refine GroundTheory.Automorphic.Parabolic.isotypicKernel_stable (ρ := (ν.comp ψ : Representation ℂ _ U)) h ?_
    rw [GroundTheory.Automorphic.Parabolic.mem_isotypicKernel] at hu ⊢
    intro F
    refine hu ⟨F.toLinearMap ∘ₗ ν g', fun x => LinearMap.ext fun w => ?_⟩
    show F (ν g' (ν (ψ x) w)) = A x (F (ν g' w))
    rw [← F.isIntertwining, ← Module.End.mul_apply, ← map_mul, ← hg', map_mul, Module.End.mul_apply]
    rfl⟩
  have hK : K = ⊥ := by
    by_contra hK
    obtain ⟨S, f, hf⟩ := hν
    refine GroundTheory.Automorphic.Parabolic.not_surjective_of_le_isotypicKernel hAc.1 hsup hωA hsm hων S
      (fun u _ => GroundTheory.Automorphic.Parabolic.mem_isotypicKernel.2 fun F => ?_) f hf
    exact map_eq_zero' hAi hmin hK F (fun v hv => GroundTheory.Automorphic.Parabolic.mem_isotypicKernel.1 hv F) u
  have hK' : isotypicKernel A (ν.comp ψ : Representation ℂ _ U) = ⊥ := congrArg Subrepresentation.toSubmodule hK
  rw [hK'] at hco
  have hle : isotypicPart A (ν.comp ψ : Representation ℂ _ U) ≤ X.toSubmodule := iSup_le fun ι => by
    rintro _ ⟨w, rfl⟩
    exact range_le hAi hmin hX.1 ι w
  rw [eq_top_of_isCompl_bot hco] at hle
  obtain rfl : X = ⊤ := top_le_iff.1 hle
  exact isSimpleOrder_iff_isAtom_top.2 hX
end UpperTheory.Lit.Full.EmbR
end

set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Full UpperTheory.Lit.Full.EmbR
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1600000
namespace UpperTheory.Lit.Full.EmbR
theorem _root_.solution (hG : GlobalTheory.Published.GeometricLemma) (hBZ : GlobalTheory.Published.BernsteinZelevinskyFiniteness) (x : IrrGL k)
    {h : ℕ} (q : Fin h → IrrGL k) (hq : ∑ a, (q a).1 = x.1) (c : Fin h) (hc : (q c).IsCusp)
    (hj : jm q hq x.rep ≠ 0) :
    ∃ (r : Fin h → IrrGL k) (hr : ∑ a, (r a).1 = x.1) (f : x.rep.IntertwiningMap (prodIrr r hr)),
      r c = q c ∧ Function.Injective f := by
  classical
  let π : GlobalTheory.SplitRead.Irr k x.1 := ⟨x.2.rep.V, x.rep, x.2.rep.smooth, x.2.rep.irr⟩
  let e := stdBlocks (fun a => (q a).1) hq
  let ψ : GL (Fin (q c).1) k →* Levi k (fun a => Fin (q a).1) :=
    MonoidHom.mulSingle (fun a => GL (Fin (q a).1) k) c
  have hfl : HasFiniteLength (jac e π.π) :=
    (hBZ k).2.1 _ _ _ e π.V π.π π.smooth (hasFiniteLength_of_isIrreducible π.irr)
  have hsub : IsSubquotient (q c).rep ((jac e π.π).comp ψ : Representation ℂ _ _) :=
    (GlobalTheory.CompanionTheory.Hypotheses₂.TD.isSubquotient_comp_mulSingle (fun a => (q a).rep) (fun a => (q a).2.rep.irr) c).trans
      (SupportUnique.isSubquotient_comp (jhMult_ne_zero_iff.1 hj) ψ)
  obtain ⟨U, _, _, ν, p, hp, hν, hνi⟩ := exists_irr_quot ψ
    (continuous_mulSingle (A := fun a => GL (Fin (q a).1) k) c) (fun g => by
      refine ⟨g c, Function.update g c 1, ?_, fun y => ?_⟩
      · funext a
        by_cases ha : a = c
        · subst ha
          simp [ψ]
        · simp [ψ, Pi.mulSingle_eq_of_ne ha, Function.update_of_ne ha]
      · funext a
        by_cases ha : a = c
        · subst ha
          simp [ψ]
        · simp [ψ, Pi.mulSingle_eq_of_ne ha, Function.update_of_ne ha])
    (q c).2.rep.irr hc.2 (isSmooth_jac e π.smooth) hfl hsub (by
      intro Y _ _ τ hτ hτs z hz
      obtain ⟨σ, hσ⟩ := GlobalTheory.CuspSupportExist.L_tens hG k _ π _ _ e Y τ hτ hτs
      obtain ⟨ω, -, hω⟩ := exists_smooth_hasCentralChar (σ c).smooth (σ c).irr
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
      obtain ⟨z, rfl⟩ := hz
      refine ⟨_, scalar_of_subquot hσ (GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap.piTensor_scalar (fun a => (σ a).π) _
        (fun a => if a = c then (ω z : ℂ) else 1) fun a v => ?_)⟩
      by_cases ha : a = c
      · subst ha
        simpa [ψ] using hω z v
      · simp [ψ, Pi.mulSingle_eq_of_ne ha, ha])
  obtain ⟨σ, hσ⟩ := GlobalTheory.CuspSupportExist.L_tens hG k _ π _ _ e U ν hνi (.of_surjective p hp)
  obtain ⟨φ, hφ⟩ := GlobalTheory.injective_of_jacquet_surjective π e hνi p hp
  have hirr : (piTensor fun a => (σ a).π).IsIrreducible :=
    GlobalTheory.ExtTensorIrr.piTensor_isIrreducible hBZ k (Fin h) (fun a => Fin (q a).1)
      (fun j => ⟨(σ j).V, (σ j).π, (σ j).smooth, (σ j).irr⟩)
  obtain ⟨ε⟩ := SupportUnique.nonempty_equiv_of_isSubquotient hνi hirr hσ
  obtain ⟨η⟩ := SupportUnique.nonempty_equiv_of_isSubquotient (q c).2.rep.irr (σ c).irr
    (SupportUnique.isSubquotient_factor (fun a => (σ a).π) c (q c).2.rep.irr
      (hν.trans (SupportUnique.isSubquotient_comp hσ ψ)))
  let Ψ := (parIndEquiv e ε.symm).trans
    (prodIrrEquiv hq (fun a => (σ a).π) (fun a => (σ a).smooth) fun a => (σ a).irr)
  exact ⟨fun a => IrrGL.of (σ a).π (σ a).smooth (σ a).irr, hq, Ψ.toIntertwiningMap.comp φ,
    (IrrGL.of_eq_of.2 ⟨η⟩).trans (IrrGL.of_rep (q c)), Ψ.toLinearEquiv.injective.comp hφ⟩
end UpperTheory.Lit.Full.EmbR
