-- Prove2me | solution 1 for UpperTheory.Lit.Full.redUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:44:46.359239+00:00
-- url     : https://prove2.me/submissions/8d3b4ca8-38e2-4199-8f47-e9cede3e9a64

import Mathlib
import Definitions.hex_3b.hex_85.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FirstIn
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_ac.hex_61.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_ab.hex_6e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FDecompL
import Definitions.hex_66.hex_c3.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_ParIndSingle
import Definitions.hex_bc.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FMultOne
import Definitions.hex_7b.hex_86.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FSocle
import Definitions.hex_7d.hex_ee.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FCount
import Definitions.hex_f1.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_GeneralLinearGroups_FRedUnique
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_DefU_AU_hasWt_mk
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_c5.hex_87.Thm_GlobalTheory_EmptyFirstBlock_trueEquiv_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_79.hex_65.Thm_GlobalTheory_JacStages_sigmaCurry_tprod
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_4c.hex_33.Thm_GlobalTheory_LocGL_IrrGL_nu_intCast_inj
import Theorems.hex_d6.hex_7b.Thm_GlobalTheory_LocGL_SupportRing_exists_hasSupport
import Theorems.hex_29.hex_da.Thm_GlobalTheory_LocGL_SupportRing_hasSupport_of_isSubquotient_prodIrr
import Theorems.hex_b7.hex_ae.Thm_GlobalTheory_LocGL_SupportRing_pc_zero
import Theorems.hex_ce.hex_0a.Thm_GlobalTheory_LocGL_SupportUnique_hasSupport_unique
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_dc.hex_72.Thm_GlobalTheory_OneBlockCell_val_valEquiv
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_7e.hex_eb.Thm_GlobalTheory_OneFunctional_Iso_trans
import Theorems.hex_a6.hex_d7.Thm_GlobalTheory_OneFunctional_conjU_coe
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_56.hex_cb.Thm_GlobalTheory_SmGL_Segment_ext_first
import Theorems.hex_37.hex_c4.Thm_GlobalTheory_SmGL_Segment_mem_carrier
import Theorems.hex_3c.hex_a8.Thm_GlobalTheory_SmGL_Segment_mem_ms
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
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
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
import Theorems.hex_42.hex_52.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_exists_hasSupport_99c0ef2bf9a6
import Theorems.hex_c0.hex_41.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_hasSupport_of_isSubquotient_prodIrr_625c59fb7fea
import Theorems.hex_b6.hex_18.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__TD_hasSupport_unique_bae9e04147a6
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
import Theorems.hex_51.hex_13.Thm_UpperTheory_Lit_Full_count
import Theorems.hex_c7.hex_fd.Thm_UpperTheory_Lit_Full_data
import Theorems.hex_60.hex_d8.Thm_UpperTheory_Lit_Full_decompL
import Theorems.hex_15.hex_73.Thm_UpperTheory_Lit_Full_multOne
import Theorems.hex_8a.hex_93.Thm_UpperTheory_Lit_Full_socle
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
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.JacStages.sigmaCurry_tprod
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
attribute [local simp] GlobalTheory.OneFunctional.conjU_coe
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
namespace UpperTheory.Lit.Full.RedU
universe u v w
private theorem ncard_pairs {A : Type u} {X : Type v} [DecidableEq A] (s : X → Multiset A)
    (hf : ∀ S, {x | s x = S}.Finite) (a : A) (R : X → Prop) (S : Multiset A) :
    {p : X × X | a ∉ s p.1 ∧ R p.2 ∧ s p.1 + s p.2 = S}.ncard =
      ∑ q ∈ S.antidiagonal.toFinset.filter (fun q => a ∉ q.1),
        {x | s x = q.1}.ncard * {x | R x ∧ s x = q.2}.ncard := by
  have hR : ∀ T, {x | R x ∧ s x = T}.Finite := fun T => (hf T).subset fun x hx => hx.2
  have h1 : {p : X × X | a ∉ s p.1 ∧ R p.2 ∧ s p.1 + s p.2 = S} =
      ⋃ q ∈ ((S.antidiagonal.toFinset.filter (fun q => a ∉ q.1) : Finset _) : Set (Multiset A × Multiset A)),
        {x | s x = q.1} ×ˢ {x | R x ∧ s x = q.2} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.coe_filter, Multiset.mem_toFinset,
      Multiset.mem_antidiagonal, Set.mem_prod]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(s p.1, s p.2), ⟨h3, h1⟩, rfl, h2, rfl⟩
    · rintro ⟨q, ⟨h3, h1⟩, e1, h2, e2⟩
      rw [e1, e2]
      exact ⟨h1, h2, h3⟩
  rw [h1, Set.Finite.ncard_biUnion (Finset.finite_toSet _) (fun q _ => (hf _).prod (hR _)),
    finsum_mem_coe_finset]
  · exact Finset.sum_congr rfl fun q _ => Set.ncard_prod
  · intro q _ q' _ hne
    refine Set.disjoint_left.2 fun p hp hp' => hne ?_
    exact Prod.ext (hp.1.symm.trans hp'.1) (hp.2.2.symm.trans hp'.2.2)
private theorem eq_of_conv {A : Type u} [DecidableEq A] (a : A) (U : Set A) (c f g : Multiset A → ℕ) (h0 : c 0 = 1)
    (h : ∀ S : Multiset A, (∀ y ∈ S, y ∈ U) →
      ∑ q ∈ S.antidiagonal.toFinset.filter (fun q => a ∉ q.1), c q.1 * f q.2 =
        ∑ q ∈ S.antidiagonal.toFinset.filter (fun q => a ∉ q.1), c q.1 * g q.2) :
    ∀ (n : ℕ) (T : Multiset A), T.card = n → (∀ y ∈ T, y ∈ U) → f T = g T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hn hT
    have h1 := h T hT
    have hm : ((0 : Multiset A), T) ∈ T.antidiagonal.toFinset.filter (fun q => a ∉ q.1) := by
      simp
    rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm] at h1
    have h2 : ∑ q ∈ (T.antidiagonal.toFinset.filter (fun q => a ∉ q.1)).erase (0, T), c q.1 * f q.2 =
        ∑ q ∈ (T.antidiagonal.toFinset.filter (fun q => a ∉ q.1)).erase (0, T), c q.1 * g q.2 := by
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hne, hq⟩ := Finset.mem_erase.1 hq
      have hq' : q.1 + q.2 = T := by
        simpa using (Finset.mem_filter.1 hq).1
      have hq0 : q.1 ≠ 0 := fun e => hne (Prod.ext e (by rw [e, zero_add] at hq'; exact hq'))
      have hc := congrArg Multiset.card hq'
      rw [Multiset.card_add] at hc
      have hp := Multiset.card_pos.2 hq0
      rw [ih q.2.card (by omega) q.2 rfl fun y hy => hT y (hq' ▸ Multiset.mem_add.2 (Or.inr hy))]
    rw [h2, h0] at h1
    simpa using h1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
private theorem nu_inj {ρ : IrrGL k} (hρ : ρ.IsCusp) {a b : ℕ} (h : ρ.nu (a : ℂ) = ρ.nu (b : ℂ)) : a = b := by
  have := (IrrGL.nu_intCast_inj hρ.1 (a := (a : ℤ)) (b := (b : ℤ))).1 (by simpa using h)
  exact_mod_cast this
private theorem first_mem (Δ : Segment k) : Δ.first ∈ Δ.ms :=
  Segment.mem_ms.2 (Segment.mem_carrier.2 ⟨0, Δ.len_pos, by simp⟩)
private theorem mem_msupp {𝔪 : Multiset (Segment k)} {x : IrrGL k} : x ∈ msupp 𝔪 ↔ ∃ Δ ∈ 𝔪, x ∈ Δ.ms :=
  Multiset.mem_bind
open Classical in
private theorem count_ms {ρ : IrrGL k} (hρ : ρ.IsCusp) {Δ : Segment k} (h : Δ.first = ρ) (n : ℕ) :
    Δ.ms.count (ρ.nu (n : ℂ)) = if n < Δ.len then 1 else 0 := by
  have hnd : Δ.ms.Nodup := by
    refine Multiset.Nodup.map (fun a b e => Fin.ext (nu_inj hρ ?_)) Finset.univ.nodup
    simpa only [Segment.term, h] using e
  rw [Multiset.count_eq_of_nodup hnd]
  refine if_congr ?_ rfl rfl
  rw [Segment.mem_ms, Segment.mem_carrier, h]
  exact ⟨fun ⟨a, ha, e⟩ => nu_inj hρ e ▸ ha, fun hn => ⟨n, hn, rfl⟩⟩
open Classical in
private theorem count_msupp {ρ : IrrGL k} (hρ : ρ.IsCusp) {Δ : Segment k} (h : Δ.first = ρ)
    (𝔪 : Multiset (Segment k)) (hm : ∀ D ∈ 𝔪, D.first = ρ) :
    (msupp 𝔪).count (ρ.nu ((Δ.len - 1 : ℕ) : ℂ)) = (msupp 𝔪).count (ρ.nu ((Δ.len : ℕ) : ℂ)) + 𝔪.count Δ := by
  induction 𝔪 using Multiset.induction_on with
  | empty => simp [msupp]
  | cons D 𝔪 ih =>
    have hD := hm D (Multiset.mem_cons_self _ _)
    have ih' := ih fun E hE => hm E (Multiset.mem_cons_of_mem hE)
    rw [← Multiset.singleton_add, msupp_add, msupp_singleton, Multiset.count_add, Multiset.count_add,
      Multiset.count_add, ih', count_ms hρ hD, count_ms hρ hD, Multiset.count_singleton]
    have hp := Δ.len_pos
    by_cases e : Δ = D
    · subst e
      rw [if_pos (by omega), if_neg (by omega), if_pos rfl]
      omega
    · have hl : Δ.len ≠ D.len := fun e' => e (Segment.ext_first (h.trans hD.symm) e')
      rw [if_neg e]
      by_cases e2 : Δ.len < D.len
      · rw [if_pos (by omega), if_pos e2]
        omega
      · rw [if_neg (by omega), if_neg e2]
        omega
private theorem start_unique {ρ : IrrGL k} (hρ : ρ.IsCusp) {𝔪 𝔫 : Multiset (Segment k)}
    (hm : ∀ D ∈ 𝔪, D.first = ρ) (hn : ∀ D ∈ 𝔫, D.first = ρ) (h : msupp 𝔪 = msupp 𝔫) : 𝔪 = 𝔫 := by
  classical
  ext Δ
  by_cases e : Δ.first = ρ
  · have h1 := count_msupp hρ e 𝔪 hm
    have h2 := count_msupp hρ e 𝔫 hn
    rw [h] at h1
    have h3 := h1.symm.trans h2
    convert Nat.add_left_cancel h3
  · rw [Multiset.count_eq_zero.2 fun hh => e (hm _ hh), Multiset.count_eq_zero.2 fun hh => e (hn _ hh)]
private theorem seg_pairs {ρ : IrrGL k} (hρ : ρ.IsCusp) (S : Multiset (IrrGL k)) (hS : ∀ y ∈ S, y ∈ up ρ) :
    {𝔪 : Multiset (Segment k) | msupp 𝔪 = S}.ncard =
      {p : Multiset (Segment k) × Multiset (Segment k) |
        ρ ∉ msupp p.1 ∧ (∀ D ∈ p.2, D.first = ρ) ∧ msupp p.1 + msupp p.2 = S}.ncard := by
  classical
  symm
  refine Set.ncard_congr (fun p _ => p.1 + p.2) ?_ ?_ ?_
  · rintro p ⟨-, -, h⟩
    exact (msupp_add _ _).trans h
  · have key : ∀ p : Multiset (Segment k) × Multiset (Segment k), ρ ∉ msupp p.1 → (∀ D ∈ p.2, D.first = ρ) →
        (p.1 + p.2).filter (fun D => D.first = ρ) = p.2 := fun p h1 h2 => by
      rw [Multiset.filter_add, Multiset.filter_eq_self.2 h2, Multiset.filter_eq_nil.2, zero_add]
      intro D hD e
      exact h1 (mem_msupp.2 ⟨D, hD, e ▸ first_mem D⟩)
    rintro p q ⟨h1, h2, -⟩ ⟨h3, h4, -⟩ e
    have e2 : p.2 = q.2 := by rw [← key p h1 h2, ← key q h3 h4]; exact congrArg _ e
    refine Prod.ext ?_ e2
    have e' : p.1 + p.2 = q.1 + q.2 := e
    rw [e2] at e'
    exact add_right_cancel e'
  · intro 𝔪 hm
    have hm' : msupp 𝔪 = S := hm
    have hs : 𝔪.filter (fun D => ¬ D.first = ρ) + 𝔪.filter (fun D => D.first = ρ) = 𝔪 := by
      rw [add_comm, Multiset.filter_add_not]
    refine ⟨(𝔪.filter (fun D => ¬ D.first = ρ), 𝔪.filter (fun D => D.first = ρ)), ⟨?_, ?_, ?_⟩, hs⟩
    · intro h
      obtain ⟨D, hD, h⟩ := mem_msupp.1 h
      obtain ⟨hD, hne⟩ := Multiset.mem_filter.1 hD
      obtain ⟨n, hn⟩ := hS D.first (hm' ▸ mem_msupp.2 ⟨D, hD, first_mem D⟩)
      obtain ⟨a, -, ha⟩ := Segment.mem_carrier.1 (Segment.mem_ms.1 h)
      rw [hn, IrrGL.nu_nu] at ha
      have h0 : n + a = 0 := nu_inj hρ (by simpa using ha)
      have hn0 : n = 0 := by omega
      exact hne (by simpa [hn0] using hn)
    · exact fun D hD => (Multiset.mem_filter.1 hD).2
    · rw [← msupp_add, hs, hm']
private theorem supp_emb {x y z : IrrGL k} (h : Emb x y z) {A B : Multiset (IrrGL k)}
    (hA : HasSupport y.rep A) (hB : HasSupport z.rep B) : HasSupport x.rep (A + B) := by
  obtain ⟨hd, f, hf⟩ := h
  have := GlobalTheory.CompanionTheory.Hypotheses₂.TD.hasSupport_of_isSubquotient_prodIrr (y := ![y, z]) (hd := hd) (t := ![A, B])
    (fun a => by fin_cases a; exacts [hA, hB]) x.2.rep.irr (.of_injective f hf)
  simpa using this
private theorem cls_pairs (hG : GlobalTheory.Published.GeometricLemma) (hB : GlobalTheory.Published.BernsteinZelevinskyFiniteness)
    (s : IrrGL k → Multiset (IrrGL k)) (hs : ∀ x A, HasSupport x.rep A ↔ s x = A) (ρ : IrrGL k)
    (S : Multiset (IrrGL k)) :
    {x : IrrGL k | s x = S}.ncard =
      {p : IrrGL k × IrrGL k | ρ ∉ s p.1 ∧ FirstIn p.2 {ρ} ∧ s p.1 + s p.2 = S}.ncard := by
  choose φ hφ using fun y z : IrrGL k => (socle hB k y z).1
  have hP : ∀ y, SuppIn y {ρ}ᶜ ↔ ρ ∉ s y := fun y =>
    ⟨fun ⟨A, hA, h⟩ hm => h ρ ((hs y A).1 hA ▸ hm) rfl,
      fun h => ⟨s y, (hs _ _).2 rfl, fun w hw e => h ((Set.mem_singleton_iff.1 e) ▸ hw)⟩⟩
  have hadd : ∀ x y z, Emb x y z → s x = s y + s z := fun x y z h =>
    (hs _ _).1 (supp_emb h ((hs _ _).2 rfl) ((hs _ _).2 rfl))
  symm
  refine Set.ncard_congr (fun p _ => φ p.1 p.2) ?_ ?_ ?_
  · rintro p ⟨-, -, h⟩
    exact (hadd _ _ _ (hφ p.1 p.2)).trans h
  · rintro p q ⟨h1, h2, -⟩ ⟨h3, h4, -⟩ e
    have e' : φ p.1 p.2 = φ q.1 q.2 := e
    have := data hG hB k {ρ}ᶜ (φ p.1 p.2) p.1 p.2 q.1 q.2 (hφ _ _) (e' ▸ hφ _ _) ((hP _).2 h1) ((hP _).2 h3)
      (by rwa [compl_compl]) (by rwa [compl_compl])
    exact Prod.ext this.1 this.2
  · intro x hx
    obtain ⟨y, z, h1, h2, h3⟩ := decompL hG hB k x {ρ}ᶜ
    refine ⟨(y, z), ⟨(hP _).1 h2, by rwa [compl_compl] at h3, (hadd _ _ _ h1).symm.trans hx⟩, ?_⟩
    exact (socle hB k y z).2 _ rfl (multOne hG hB k {ρ}ᶜ y z _ rfl h2 h3) _ _ (hφ y z) h1
end UpperTheory.Lit.Full.RedU
end

set_option autoImplicit false
open Filter Topology GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult UpperTheory.Lit.Cas UpperTheory.Lit.Red
open UpperTheory.Lit.Full.RedU
namespace UpperTheory.Lit.Full
theorem _root_.solution :
    GlobalTheory.Published.GeometricLemma → GlobalTheory.Published.BernsteinZelevinskyFiniteness → GlobalTheory.Published.ZelevinskyPolynomialRing → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ρ : IrrGL k), ρ.IsCusp → ∀ (T : Multiset (IrrGL k)), (∀ y ∈ T, y ∈ up ρ) → ∀ x : IrrGL k, HasSupport x.rep T → FirstIn x {ρ} → (∃ 𝔪 : Multiset (Segment k), msupp 𝔪 = T ∧ ∀ Δ ∈ 𝔪, Δ.first = ρ) ∧ ∀ x' : IrrGL k, HasSupport x'.rep T → FirstIn x' {ρ} → x' = x := by
  classical
  intro hG hB hZ k _ _ _ _ ρ hρ T hT x hx hxF
  choose s hs0 using fun x : IrrGL k => GlobalTheory.CompanionTheory.Hypotheses₂.TD.exists_hasSupport hB hG x
  have hs : ∀ (x : IrrGL k) A, HasSupport x.rep A ↔ s x = A := fun x A =>
    ⟨fun h => GlobalTheory.CompanionTheory.Hypotheses₂.TD.hasSupport_unique hG hB (hs0 x) h, fun h => h ▸ hs0 x⟩
  have hc := count hG hB hZ k
  simp only [hs] at hc
  have h0 : {𝔪 : Multiset (Segment k) | msupp 𝔪 = 0}.ncard = 1 := by
    refine Set.ncard_eq_one.2 ⟨0, ?_⟩
    ext 𝔪
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    refine ⟨fun h => Multiset.eq_zero_of_forall_notMem fun D hD => ?_, fun h => by simp [h, msupp]⟩
    have : D.first ∈ msupp 𝔪 := mem_msupp.2 ⟨D, hD, first_mem D⟩
    simp [h] at this
  have key := eq_of_conv ρ (up ρ) (fun S => {𝔪 : Multiset (Segment k) | msupp 𝔪 = S}.ncard)
    (fun S => {x : IrrGL k | FirstIn x {ρ} ∧ s x = S}.ncard)
    (fun S => {𝔪 : Multiset (Segment k) | (∀ D ∈ 𝔪, D.first = ρ) ∧ msupp 𝔪 = S}.ncard) h0
    (fun S hS => by
      have e1 := ncard_pairs s (fun S => (hc S).1) ρ (fun x => FirstIn x {ρ}) S
      have e2 := ncard_pairs (msupp (k := k)) (fun S => (hc S).2.1) ρ (fun 𝔪 => ∀ D ∈ 𝔪, D.first = ρ) S
      rw [← e2, ← seg_pairs hρ S hS, ← (hc S).2.2, cls_pairs hG hB s hs ρ S, e1]
      exact Finset.sum_congr rfl fun q _ => by rw [(hc q.1).2.2]) _ T rfl hT
  have hfin : {x : IrrGL k | FirstIn x {ρ} ∧ s x = T}.Finite := (hc T).1.subset fun x hx => hx.2
  have hxm : x ∈ {x : IrrGL k | FirstIn x {ρ} ∧ s x = T} := ⟨hxF, (hs _ _).1 hx⟩
  have hpos := (Set.ncard_pos hfin).2 ⟨x, hxm⟩
  have hle : {𝔪 : Multiset (Segment k) | (∀ D ∈ 𝔪, D.first = ρ) ∧ msupp 𝔪 = T}.ncard ≤ 1 :=
    (Set.ncard_le_one ((hc T).2.1.subset fun x hx => hx.2)).2 fun a ha b hb =>
      start_unique hρ ha.1 hb.1 (ha.2.trans hb.2.symm)
  refine ⟨?_, fun x' hx' hF' => ?_⟩
  · obtain ⟨𝔪, h1, h2⟩ := Set.nonempty_of_ncard_ne_zero (key ▸ hpos.ne' :
      {𝔪 : Multiset (Segment k) | (∀ D ∈ 𝔪, D.first = ρ) ∧ msupp 𝔪 = T}.ncard ≠ 0)
    exact ⟨𝔪, h2, h1⟩
  · exact (Set.ncard_le_one hfin).1 (key.le.trans hle) x' ⟨hF', (hs _ _).1 hx'⟩ x hxm
end UpperTheory.Lit.Full
