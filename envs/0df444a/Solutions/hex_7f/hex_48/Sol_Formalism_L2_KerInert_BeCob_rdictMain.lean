-- Prove2me | solution 1 for Formalism.L2.KerInert.BeCob.rdictMain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:37:55.10284+00:00
-- url     : https://prove2.me/submissions/9e4c4238-68c8-4d3f-b072-ed8676e9de78

import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_b3.hex_74.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_MMRead
import Definitions.hex_6d.hex_8b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FormalExponentialAgree
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_e5.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ExistsWittSeriesInverseFormalGroupIso
import Definitions.hex_cc.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsModel
import Definitions.hex_b0.hex_f8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepDict
import Theorems.hex_a9.hex_4f.Thm_Formalism_L2_KerInert_WeierstrassScaling_isWq_scale
import Theorems.hex_8a.hex_b8.Thm_Formalism_L2_KerInert_WeierstrassScaling_flog_scale
import Theorems.hex_4b.hex_7f.Thm_Formalism_L2_KerInert_WeierstrassScaling_subst_Cmul_rescale
import Theorems.hex_63.hex_61.Thm_Formalism_L2_KerInert_WeierstrassScaling_scC_mul_uinv
import Theorems.hex_d9.hex_0a.Thm_Formalism_L2_KerInert_WeierstrassScaling_ePhi1_scale
import Theorems.hex_a5.hex_6c.Thm_Formalism_L2_KerInert_WeierstrassScaling_isModel_scale
import Theorems.hex_8d.hex_3b.Thm_Formalism_L2_KerInert_WeierstrassScaling_dict_core
import Theorems.hex_93.hex_9f.Thm_Formalism_DworkPowerSeriesWeights_constantCoeff_mvExp
import Theorems.hex_df.hex_93.Thm_Formalism_DworkPowerSeriesWeights_subst_mvExp
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_4d.hex_4c.Thm_Formalism_HC_PChar_inv_inv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c1.hex_a9.Thm_Formalism_InvariantFactorPaths_G7_DworkIntegrality_constantCoeff_mvExp
import Theorems.hex_31.hex_ad.Thm_Formalism_InvariantFactorPaths_G7_FormalGroupLaws_map_cob
import Theorems.hex_cf.hex_53.Thm_Formalism_InvariantFactorPaths_G7_LogarithmEquivalence_simeqRules
import Theorems.hex_56.hex_74.Thm_Formalism_InvariantFactorPaths_G7_Top_lawExists
import Theorems.hex_ac.hex_57.Thm_Formalism_InvariantFactorPaths_G7_Top_simeqRules
import Theorems.hex_e7.hex_c9.Thm_Formalism_InvariantFactorPaths_G7_TwoS_subst_mvExp
import Theorems.hex_17.hex_1c.Thm_Formalism_L2_Col_BasePi_ne_zero
import Theorems.hex_23.hex_21.Thm_Formalism_L2_G_Pend_beRat_of
import Theorems.hex_bd.hex_e6.Thm_Formalism_L2_G_Pend_exRat_of
import Theorems.hex_a2.hex_30.Thm_Formalism_L2_G_Pend_norm_wToC_unit
import Theorems.hex_ed.hex_1d.Thm_Formalism_L2_G_Pend_wToC_mem_Wp
import Theorems.hex_75.hex_e6.Thm_Formalism_L2_G_Pend_witt_fraction_to_Cp_algebraMap
import Theorems.hex_96.hex_4c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_g2_g3_eq_periodPair
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f9.hex_ca.Thm_Formalism_L2_KerInert_BeCob_beta_coefficients
import Theorems.hex_bf.hex_8f.Thm_Formalism_L2_KerInert_BeCob_cc_beLT
import Theorems.hex_51.hex_c5.Thm_Formalism_L2_KerInert_BeCob_coboundary_equivalence
import Theorems.hex_d3.hex_b1.Thm_Formalism_L2_KerInert_BeCob_coboundary_exact
import Theorems.hex_c2.hex_54.Thm_Formalism_L2_KerInert_BeCob_ips
import Theorems.hex_35.hex_68.Thm_Formalism_L2_KerInert_BeCob_lgF_eq_logF
import Theorems.hex_f0.hex_2c.Thm_Formalism_L2_KerInert_BeCob_map_cob
import Theorems.hex_36.hex_b3.Thm_Formalism_L2_KerInert_BeCob_phase_compatibility
import Theorems.hex_86.hex_c6.Thm_Formalism_L2_KerInert_BeCob_short_exact_isomorphism
import Theorems.hex_c7.hex_d8.Thm_Formalism_L2_KerInert_BeCob_thetaTie_of
import Theorems.hex_d1.hex_71.Thm_Formalism_L2_KerInert_BeCob_v_integral
import Theorems.hex_23.hex_cf.Thm_Formalism_L2_KerInert_Dict_ePhi1_eq
import Theorems.hex_d8.hex_cf.Thm_Formalism_L2_KerInert_Dict_formal_phase_agree
import Theorems.hex_81.hex_d3.Thm_Formalism_L2_KerInert_Dict_phWAll_of
import Theorems.hex_ac.hex_b5.Thm_Formalism_L2_KerInert_Sigma_g_change
import Theorems.hex_f3.hex_e9.Thm_Formalism_L2_KerInert_Sigma_inv_good
import Theorems.hex_7e.hex_01.Thm_Formalism_L2_KerInert_Sigma_s2_in_unramified_closure
import Theorems.hex_36.hex_7a.Thm_Formalism_L2_KerInert_Sigma_secondEisensteinAlgebraic
import Theorems.hex_44.hex_d2.Thm_Formalism_L2_KerInert_Sigma_sgSer_eq
import Theorems.hex_3d.hex_3f.Thm_Formalism_L2_KerInert_Sigma_sigmaCurveInert_of
import Theorems.hex_ff.hex_3d.Thm_Formalism_L2_KerInert_Sigma_wModel_g
import Theorems.hex_dd.hex_f4.Thm_Formalism_L2_KerInert_Sigma_wpReg_eq
import Theorems.hex_5f.hex_7e.Thm_Formalism_L2_KerInert_Sigma_wp_sub_kur
import Theorems.hex_57.hex_c2.Thm_Formalism_L2_KerInert_lamExt
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_f7.hex_70.Thm_Formalism_L2_Th1_B_KFin_norm_coe
import Theorems.hex_fb.hex_05.Thm_Formalism_L2_Th1_B_KNorm_n3
import Theorems.hex_44.hex_27.Thm_Formalism_L2_Th1_B_Map_map_cob
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_95.hex_52.Thm_Formalism_L2_Th1_B_curveSigma
import Theorems.hex_00.hex_61.Thm_Formalism_L2_Th1_CM_cm4
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_c7.hex_d9.Thm_Formalism_L2_Th1_C_IntegralMvPolynomialLemmas_constantCoeff_mvExp
import Theorems.hex_d6.hex_dc.Thm_Formalism_L2_Th1_C_constantCoeff_mvExp
import Theorems.hex_3d.hex_f0.Thm_Formalism_L2_Th1_C_mvExp_mul_neg
import Theorems.hex_05.hex_1c.Thm_Formalism_L2_Th1_C_mvExp_sub_mul
import Theorems.hex_50.hex_c7.Thm_Formalism_L2_Th1_C_subst_mvExp
import Theorems.hex_88.hex_a3.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_wpReg_eq
import Theorems.hex_0a.hex_35.Thm_Formalism_L2_Th1_D_FAux_cc_phFF
import Theorems.hex_ed.hex_6e.Thm_Formalism_L2_Th1_D_FAux_norm_coe
import Theorems.hex_df.hex_c7.Thm_Formalism_L2_Th1_D_FAux_thetaS_map
import Theorems.hex_a5.hex_04.Thm_Formalism_L2_Th1_D_denseOK
import Theorems.hex_c7.hex_ac.Thm_Formalism_L2_Th1_D_normUnits
import Theorems.hex_f1.hex_6c.Thm_Formalism_L2_Th1_D_nrDense
import Theorems.hex_07.hex_96.Thm_Formalism_L2_Th1_D_sqrtKur
import Theorems.hex_3a.hex_93.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_id
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_d9.hex_de.Thm_Formalism_L2_Th1_E_Joints_map_phFF
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_f1.hex_fc.Thm_Formalism_L2_Th1_F2_lamOfLat
import Theorems.hex_b2.hex_3e.Thm_Formalism_L2_Th1_F_CmBy_ne_zero
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_f0.hex_96.Thm_Formalism_L2_Th1_F_discNeZero
import Theorems.hex_3e.hex_5d.Thm_Formalism_L2_Th1_F_homogeneity
import Theorems.hex_27.hex_7d.Thm_Formalism_L2_Th1_F_seriesScale
import Theorems.hex_d8.hex_fc.Thm_Formalism_L2_Th1_F_sigmaScale
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_b7.hex_a4.Thm_Formalism_L2_Th1_Top_CalcPAux_inv_mem
import Theorems.hex_b3.hex_c0.Thm_Formalism_L2_Th1_Top_frobExistsH
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_50.hex_bb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_ne_zero
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_de.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_ne_zero
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_67.hex_1d.Thm_Formalism_MainNotions_ShortIntervalPrimes_zero_ne_one
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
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
import Theorems.hex_a6.hex_bb.Thm_P2M_Formalism_L2_KerInert_BeCob_cc_lgF__78d03c46d3a1
import Theorems.hex_02.hex_fb.Thm_P2M_Formalism_L2_KerInert_JetsModel_wModel___ab53d22dbda3
import Theorems.hex_90.hex_7f.Thm_P2M_Formalism_L2_KerInert_Sigma_invAlg__f87bc909e53a
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
import Theorems.hex_5a.hex_7a.Thm_PI_KLW_Unimod_add_mem
import Theorems.hex_8e.hex_e6.Thm_PI_KerTens_W_key
import Theorems.hex_5f.hex_b3.Thm_PI_RayBoundIQW_key
import Theorems.hex_9a.hex_1f.Thm_PI_TwoDivisibility_key
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
import Theorems.hex_fc.hex_e3.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_symm
import Theorems.hex_24.hex_e0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_trans
import Theorems.hex_21.hex_d5.Thm_ReciprocityTheory_ChartRestriction_L1_cm4
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.BeCob
open NumberField Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D
open Formalism.MainNotions.GL3Theta (G1 At InertK ModelOverW)
open Formalism.L2.G.Pend (k0ToC wToC LTIso beLT epOf BeRat)
open Formalism.InvariantFactorPaths.G7 (cob lgF UnrOK IsLawOfLog at1)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.DworkPowerSeriesWeights (Integral)
namespace Formalism.L2.KerInert.BeCob
theorem _root_.solution : Formalism.L2.KerInert.Rep.CurveDict := by
  have hInv := Sigma.invAlg'
  have hS2 := Sigma.secondEisensteinAlgebraic
  have hPhW : PhWAll := Dict.phWAll_of (Sigma.sigmaCurveInert_of Sigma.invAlg' Sigma.secondEisensteinAlgebraic)
  have hBC := beta_coefficients
  have hCE := coboundary_exact
  have hCS := coboundary_equivalence
  have hPT := phase_compatibility
  have hTT := thetaTie_of short_exact_isomorphism
  intro D cc δ l _ g hLT hAt h5 hIn hOW
  have hp : l.Prime := Fact.out
  obtain ⟨hcurve, -, hδ12, hLam, hOk⟩ := id hAt
  have hcc : cc ≠ ⊥ := hcurve.1
  have hδ : δ ≠ 0 := by
    intro h0
    obtain ⟨⟨L1, hL1⟩, -⟩ := Formalism.L2.Th1.F2.lamOfLat D cc 1 hcc one_ne_zero
    obtain ⟨e2, e3⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.g2_g3_eq_periodPair _ L1 (congrArg (fun A : AddSubgroup ℂ => (A : Set ℂ)) hL1)
    have hd := Formalism.L2.Th1.F.discNeZero L1
    apply hd
    have h12 := hδ12
    unfold Formalism.MainNotions.TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice Formalism.MainNotions.TaylorLogMetric.discr at h12
    rw [h0, e2, e3] at h12
    rw [← h12]; norm_num
  obtain ⟨⟨L, hL⟩, hCM⟩ := Formalism.L2.Th1.F2.lamOfLat D cc δ hcc hδ
  have hLg : g.abelian₂ = L.lattice.toAddSubgroup := hLam.trans hL.symm
  obtain ⟨hg2, hg3⟩ := hInv D cc δ hcurve hδ12 L hL
  have hs := hS2 D cc δ hcurve hδ12 L hL
  set a2 : Formalism.MainNotions.TaylorLogMetric.Qbar := ⟨L.g₂, hg2⟩ with ha2
  set a3 : Formalism.MainNotions.TaylorLogMetric.Qbar := ⟨L.g₃, hg3⟩ with ha3
  set s0 : Formalism.MainNotions.TaylorLogMetric.Qbar := ⟨Formalism.L2.Th1.F.s2 L, hs⟩ with hs0
  obtain ⟨e2, e3⟩ := Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.g2_g3_eq_periodPair _ L (congrArg (fun A : AddSubgroup ℂ => (A : Set ℂ)) hLg.symm)
  have hser : Formalism.MainNotions.TaylorLogMetric.sgSer g.lam g.abelian₂ =
      Formalism.L2.Th1.B.sgStar (g.lam s0) (Formalism.L2.Th1.F.pOf (g.lam a2) (g.lam a3)) := by
    rw [hLg]; exact Sigma.sgSer_eq g.lam L a2 a3 s0 rfl rfl rfl
  have hW0 := Sigma.wModel_g g.lam g.abelian₂ a2 a3 e2 e3
  set εu : ℂ_[l] := ((g.C.u⁻¹ : ℂ_[l]ˣ) : ℂ_[l]) with hεu
  have hεne : εu ≠ 0 := Units.ne_zero _
  obtain ⟨c2, c3⟩ := Sigma.g_change g.C (Formalism.MainNotions.TaylorLogMetric.wModel g.lam g.abelian₂)
  have gW2 : Formalism.L2.Th1.A.g₂ g.W = εu ^ 4 * g.lam a2 := by rw [← hW0.1]; exact c2
  have gW3 : Formalism.L2.Th1.A.g₃ g.W = εu ^ 6 * g.lam a3 := by rw [← hW0.2]; exact c3
  have hwp : Formalism.L2.Th1.A.wpReg g.W =
      PowerSeries.C (εu ^ 2) * PowerSeries.rescale εu (Formalism.L2.Th1.F.pOf (g.lam a2) (g.lam a3)) := by
    rw [Sigma.wpReg_eq, gW2, gW3]
    exact (Formalism.L2.Th1.F.seriesScale ℂ_[l] (g.lam a2) (g.lam a3) εu).2.2.2.1
  set s2 : ℂ_[l] := εu ^ 2 * g.lam s0 with hs2def
  have hR : PowerSeries.rescale εu (Formalism.MainNotions.TaylorLogMetric.sgSer g.lam g.abelian₂) = PowerSeries.C εu * Formalism.L2.Th1.B.sgW g.W s2 := by
    unfold Formalism.L2.Th1.B.sgW
    rw [hser, hwp]
    exact ((Formalism.L2.Th1.F.sigmaScale ℂ_[l] (Formalism.L2.Th1.F.pOf (g.lam a2) (g.lam a3)) (g.lam s0) εu).2).symm
  have hph : g.ph = Formalism.L2.Th1.B.phW g.W s2 := Dict.formal_phase_agree l g s2 hOk hR
  have hcc0 : PowerSeries.constantCoeff g.ph = 0 := by
    rw [hph]; exact (Formalism.L2.Th1.B.curveSigma ℂ_[l] g.W s2).1

  obtain ⟨ι, hι⟩ := Formalism.L2.KerInert.lamExt l g.lam
  have hdp : D.host.d.Prime := D.host.hyp.2.1
  have hsqf : Squarefree D.host.d := hdp.squarefree
  have hd4 : D.host.d % 4 = 3 := by have := D.host.hyp.2.2.2.1; omega
  have hns : ¬ IsSquare ((-(D.host.d : ℤ) : ℤ) : ZMod l) := ZMod.nonsquare_of_jacobiSym_eq_neg_one hIn
  have hsq' : ¬ ∃ a : ZMod l, a ^ 2 = -(D.host.d : ZMod l) := by
    rintro ⟨a, ha⟩; apply hns; exact ⟨a, by push_cast; rw [← ha]; ring⟩
  have hpd : ¬ l ∣ D.host.d := by
    intro h; apply hsq'; refine ⟨0, ?_⟩
    rw [(ZMod.natCast_eq_zero_iff _ _).2 h]; ring
  have hcmby : Formalism.L2.Th1.CM.HasCMBy D.host.d L := by
    intro ω hω
    have h1 := hCM ω (by rw [← hL]; exact hω)
    rw [← hL] at h1
    have e : Formalism.L2.Th1.CM.omegaK D.host.d = Formalism.L2.Th1.F.cmTheta 1 D.host.d := by
      unfold Formalism.L2.Th1.CM.omegaK Formalism.L2.Th1.F.cmTheta; push_cast; ring
    rw [e]; exact h1
  have hιg2 : ι L.g₂ = g.lam a2 := hι a2
  have hιg3 : ι L.g₃ = g.lam a3 := hι a3
  have hιs : ι (Formalism.L2.Th1.F.s2 L) = g.lam s0 := hι s0
  obtain ⟨i1, i2, i3, i4, i6, hΔ⟩ := hOk.1
  obtain ⟨w1, w2, w3, w4, w6⟩ := hOW
  obtain ⟨k2, k3, n2, n3, nd⟩ := Sigma.inv_good g.W h5 i1 i2 i3 i4 i6 hΔ w1 w2 w3 w4 w6
  have ks : s2 ∈ MaximalUnramifiedExtension l := by
    have k2' := k2; have k3' := k3; have n2' := n2; have n3' := n3; have nd' := nd
    rw [gW2, ← hιg2] at k2' n2'
    rw [gW3, ← hιg3] at k3' n3'
    rw [gW2, gW3, ← hιg2, ← hιg3] at nd'
    rw [hs2def, ← hιs]
    exact Sigma.s2_in_unramified_closure D.host.d L hsqf hd4 hcmby l h5 hpd ι εu hεne k2' k3' n2' n3' nd'
  have heW : eLT hLT ∈ Formalism.MainNotions.GL3Theta.Wp l := Formalism.L2.G.Pend.wToC_mem_Wp l _
  have he1 : ‖eLT hLT‖ = 1 := Formalism.L2.G.Pend.norm_wToC_unit l _
  have ke : (eLT hLT)⁻¹ ∈ MaximalUnramifiedExtension l := inv_mem (Sigma.wp_sub_kur _ heW)
  set G2 : MaximalUnramifiedExtension l := ⟨_, k2⟩ with hG2
  set G3 : MaximalUnramifiedExtension l := ⟨_, k3⟩ with hG3
  set S2 : MaximalUnramifiedExtension l := ⟨s2, ks⟩ with hS2d
  set E : MaximalUnramifiedExtension l := ⟨(eLT hLT)⁻¹, ke⟩ with hEd
  have hE1 : ‖E‖ = 1 := by
    show ‖(eLT hLT)⁻¹‖ = 1
    rw [norm_inv, he1, inv_one]
  have hth : ∀ n, ‖PowerSeries.coeff n (thetaS l G2 G3 E)‖ ≤ 1 := by
    intro n
    have hm := FAux.thetaS_map (MaximalUnramifiedExtension l).subtype (l := l) hp.two_le G2 G3 E
    rw [← FAux.norm_coe l, ← PowerSeries.coeff_map, hm]
    exact hTT l h5 g hLT hOk n

  have hgood : Formalism.L2.Th1.CM.IsGoodModel l L ι (G2 : ℂ_[l]) (G3 : ℂ_[l]) := by
    refine ⟨k2, k3, n2, n3, nd, εu, hεne, ?_, ?_⟩
    · show Formalism.L2.Th1.A.g₂ g.W = _
      rw [hιg2]; exact gW2
    · show Formalism.L2.Th1.A.g₃ g.W = _
      rw [hιg3]; exact gW3
  set c : ℂ := ι.symm εu⁻¹ with hcdef
  have hιc : ι c = εu⁻¹ := by rw [hcdef]; exact ι.apply_symm_apply _
  have hc : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hιc; exact inv_ne_zero hεne hιc.symm
  obtain ⟨-, -, -, -, -, -, hs2c, -, -, hg2c, hg3c⟩ := Formalism.L2.Th1.F.homogeneity L c hc
  have h2c : (G2 : ℂ_[l]) = ι (Formalism.L2.Th1.F.scalePair L c hc).g₂ := by
    show Formalism.L2.Th1.A.g₂ g.W = _
    rw [hg2c, map_mul, map_inv₀, map_pow, hιc, hιg2, gW2, inv_pow, inv_inv]
  have h3c : (G3 : ℂ_[l]) = ι (Formalism.L2.Th1.F.scalePair L c hc).g₃ := by
    show Formalism.L2.Th1.A.g₃ g.W = _
    rw [hg3c, map_mul, map_inv₀, map_pow, hιc, hιg3, gW3, inv_pow, inv_inv]
  have hsc : (S2 : ℂ_[l]) = ι (Formalism.L2.Th1.F.s2 (Formalism.L2.Th1.F.scalePair L c hc)) := by
    show s2 = _
    rw [hs2c, map_mul, map_inv₀, map_pow, hιc, hιs, hs2def, inv_pow, inv_inv]
  have hNR : ∀ σ : MaximalUnramifiedExtension l →+* MaximalUnramifiedExtension l, UnrOK (MaximalUnramifiedExtension l) l σ →
      ∀ α : MaximalUnramifiedExtension l, ‖α‖ = 1 → σ (σ α) = α → NormRel l σ (phFF l G2 G3 S2 E) α := by
    intro σ hσ α hα hσα
    have hw := (sqrtKur D.host.d hsqf hd4 l h5 hsq' ι).1
    have hmem : ∀ m n : ℤ, ι ((m : ℂ) + (n : ℂ) * omegaK D.host.d) ∈ MaximalUnramifiedExtension l := by
      intro m n
      rw [map_add, map_mul, map_intCast, map_intCast]
      exact add_mem (intCast_mem _ m) (mul_mem (intCast_mem _ n) hw)
    let S : Set (MaximalUnramifiedExtension l) := {a | ∃ m n : ℤ, ¬ (l : ℤ) ∣ normInt D.host.d m n ∧
      (a : ℂ_[l]) = ι ((m : ℂ) + (n : ℂ) * omegaK D.host.d)}
    refine normUnits (MaximalUnramifiedExtension l) l σ hσ (phFF l G2 G3 S2 E) (FAux.cc_phFF (by omega) _ _ _ _) S ?_ α ?_
    · rintro a ⟨m, n, hmn, ha⟩
      exact nrDense Formalism.L2.Th1.CM.cm4 D.host.d L hsqf hd4 hcmby l h5 hpd hsq' ι G2 G3 E S2 hgood hE1 hth
        c hc h2c h3c hsc σ hσ m n hmn a ha
    · intro e he
      obtain ⟨m, n, hmn, hclose⟩ := denseOK D.host.d hsqf hd4 l h5 hsq' ι σ hσ α hα hσα e he
      exact ⟨⟨_, hmem m n⟩, ⟨m, n, hmn, rfl⟩, by simpa using hclose⟩

  have hBR : BeRat g (eLT hLT) := by
    have hphW := hPhW D l cc δ g hAt h5 hIn ⟨w1, w2, w3, w4, w6⟩
    have hB := hBC l g hOk ⟨w1, w2, w3, w4, w6⟩ hphW
    show BeRat g (wToC l (epOf hLT : Formalism.MainNotions.FormalGroupSystem.WW l))
    rw [← Formalism.L2.G.Pend.witt_fraction_to_Cp_algebraMap l]
    exact Formalism.L2.G.Pend.beRat_of g hOk.2.2.1 hB (Formalism.L2.G.Pend.exRat_of g hOk ⟨w1, w2, w3, w4, w6⟩) _
  obtain ⟨σ0, hσ0⟩ := Formalism.L2.Th1.Top.frobExistsH l h5
  obtain ⟨F0, hF0⟩ := (Formalism.InvariantFactorPaths.G7.Top.lawExists (MaximalUnramifiedExtension l) l hσ0.1 hσ0.2.2.1).1
  have tie : ∀ F : MvPowerSeries (Fin 2) (MaximalUnramifiedExtension l), IsLawOfLog l F →
      Formalism.InvariantFactorPaths.G7.Simeq (MvPowerSeries.map (k0ToC l) (inParam l (beLT hLT)))
        (MvPowerSeries.map (MaximalUnramifiedExtension l).subtype (cob F (phFF l G2 G3 S2 E))) := by
    intro F hF
    rw [hCE l g hLT hOk hBR F hF, map_cob (MaximalUnramifiedExtension l).subtype F hF.1,
      Formalism.L2.Th1.E.Joints.map_phFF (MaximalUnramifiedExtension l).subtype hp.two_le]
    refine hCS ℂ_[l] _ (by rw [MvPowerSeries.constantCoeff_map, hF.1, map_zero]) ?_ _ _ (hPT l g hLT hOk s2 hph)
    intro n
    rw [MvPowerSeries.coeff_map]
    exact hF.2.1 n

  have hlamg : g.abelian₂ = Formalism.MainNotions.TaylorLogMetric.lamOf D cc δ := hLam
  have hΔW : g.W.Δ = εu ^ 12 := by
    show (g.C • Formalism.MainNotions.TaylorLogMetric.wModel g.lam g.abelian₂).Δ = εu ^ 12
    rw [WeierstrassCurve.variableChange_Δ, hlamg,
      Formalism.L2.KerInert.JetsModel.wModel_Δ D cc δ hcurve hδ12 g.lam, mul_one]
  have hΔ1 : ‖g.W.Δ‖ = 1 := hOk.1.2.2.2.2.2
  have hεu1 : ‖εu‖ = 1 := by
    have := hΔ1
    rw [hΔW, norm_pow] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hnorm : ‖εu * (eLT hLT)⁻¹‖ = 1 := by rw [norm_mul, norm_inv, he1, hεu1, inv_one, one_mul]

  obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq g.W.Δ (show 0 < 12 by norm_num)
  have hν1 : ‖ν‖ = 1 := by
    have := congrArg norm hν
    rw [norm_pow, hΔ1] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this
  have hν0 : ν ≠ 0 := by
    intro h; rw [h, norm_zero] at hν1; exact zero_ne_one hν1
  have hp2 : l ≠ 2 := by omega
  set C' := Formalism.L2.KerInert.WeierstrassScaling.scC ν hν0 * g.C with hC'
  set wq' := PowerSeries.rescale ν⁻¹ g.wq with hwq'
  have hC'W : C' • Formalism.MainNotions.TaylorLogMetric.wModel g.lam g.abelian₂ = Formalism.L2.KerInert.WeierstrassScaling.scC ν hν0 • g.W := mul_smul _ _ _
  have hM : Formalism.MainNotions.TaylorLogMetric.IsModel g.lam g.abelian₂ C' :=
    Formalism.L2.KerInert.WeierstrassScaling.isModel_scale g.lam g.abelian₂ g.C hOk.1 ν hν0 hν1 hν
  have hWq : Formalism.MainNotions.TaylorLogMetric.IsWq (C' • Formalism.MainNotions.TaylorLogMetric.wModel g.lam g.abelian₂) wq' := by
    rw [hC'W]; exact Formalism.L2.KerInert.WeierstrassScaling.isWq_scale ν hν0 _ _ hOk.2.1

  have hex := hOk.2.2.1
  have hinv := hOk.2.2.2
  set v := vLT hLT with hvdef
  set A : PowerSeries ℂ_[l] := PowerSeries.C (eLT hLT)⁻¹ * lgF ℂ_[l] l with hAdef
  have hA0 : PowerSeries.constantCoeff A = 0 := by rw [hAdef, map_mul, cc_lgF', mul_zero]
  have hAs : PowerSeries.HasSubst A := PowerSeries.HasSubst.of_constantCoeff_zero' hA0
  have hexs : PowerSeries.HasSubst g.ex := PowerSeries.HasSubst.of_constantCoeff_zero' hex
  have hv0 : PowerSeries.constantCoeff v = 0 := by
    rw [hvdef, vLT]
    exact PowerSeries.constantCoeff_subst_eq_zero hA0 _ hex
  have hvs : PowerSeries.HasSubst v := PowerSeries.HasSubst.of_constantCoeff_zero' hv0
  have hvl : PowerSeries.subst v g.l = A := by
    rw [hvdef, vLT, ← hAdef, ← PowerSeries.subst_comp_subst_apply hexs hAs, hinv, PowerSeries.subst_X hAs]
  set hh : PowerSeries ℂ_[l] := PowerSeries.C ν * v with hhdef
  have hh0 : PowerSeries.constantCoeff hh = 0 := by rw [hhdef, map_mul, hv0, mul_zero]
  have hhI : ∀ n, Formalism.MainNotions.TaylorLogMetric.IsIntP (PowerSeries.coeff n hh) := by
    intro n
    unfold Formalism.MainNotions.TaylorLogMetric.IsIntP
    rw [hhdef, PowerSeries.coeff_C_mul, norm_mul, hν1, one_mul]
    exact v_integral hOk hLT n
  have hlog : PowerSeries.subst hh (Formalism.MainNotions.TaylorLogMetric.flog (C' • Formalism.MainNotions.TaylorLogMetric.wModel g.lam g.abelian₂) wq') =
      PowerSeries.C (ν * (eLT hLT)⁻¹) * PowerSeries.map (k0ToC l) (Formalism.MainNotions.FormalGroupSystem.logF l) := by
    have hs : PowerSeries.HasSubst hh := PowerSeries.HasSubst.of_constantCoeff_zero' hh0
    rw [hC'W, hwq', Formalism.L2.KerInert.WeierstrassScaling.flog_scale ν hν0, ← PowerSeries.smul_eq_C_mul,
      PowerSeries.subst_smul hs, hhdef, Formalism.L2.KerInert.WeierstrassScaling.subst_Cmul_rescale ν hν0 v _ hv0]
    change ν • PowerSeries.subst v g.l = _
    rw [hvl, hAdef, lgF_eq_logF, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul]

  set phC : PowerSeries ℂ_[l] := phFF l (Formalism.L2.Th1.A.g₂ g.W) (Formalism.L2.Th1.A.g₃ g.W) s2 (eLT hLT)⁻¹ with hphC
  have hphL : Formalism.L2.Th1.Top.phL l G2 G3 S2 E = phC := by
    unfold Formalism.L2.Th1.Top.phL
    rw [Formalism.L2.Th1.E.Joints.map_phFF (MaximalUnramifiedExtension l).subtype hp.two_le]
    rfl
  have hphC0 : PowerSeries.constantCoeff phC = 0 := by
    rw [← hphL]; unfold Formalism.L2.Th1.Top.phL
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, FAux.cc_phFF (by omega) _ _ _ _, map_zero]
  set ψ : PowerSeries ℂ_[l] := psiLT hLT with hψdef
  have hψ0 : PowerSeries.constantCoeff ψ = 0 := by
    rw [hψdef, psiLT]; exact PowerSeries.constantCoeff_subst_eq_zero hv0 _ hcc0
  have hsym := (Formalism.InvariantFactorPaths.G7.Top.simeqRules ℂ_[l] Unit).2.1 _ _ (hPT l g hLT hOk s2 hph)
  set V : PowerSeries ℂ_[l] := Formalism.L2.Th1.C.mvExp (phC - ψ) with hVdef
  have hV : ∀ n, Formalism.MainNotions.TaylorLogMetric.IsIntP (PowerSeries.coeff n V) := fun n => ips hsym.2 n
  have hsubE : PowerSeries.subst hh (Formalism.MainNotions.TaylorLogMetric.ePhi1 g.lam g.abelian₂ C' wq') = Formalism.L2.Th1.C.mvExp (-ψ) := by
    rw [hC', hwq', Formalism.L2.KerInert.WeierstrassScaling.ePhi1_scale, hhdef,
      Formalism.L2.KerInert.WeierstrassScaling.subst_Cmul_rescale ν hν0 v _ hv0, Dict.ePhi1_eq g s2 hOk hR, ← hph]
    have hn : PowerSeries.constantCoeff (-g.ph) = 0 := by rw [map_neg, hcc0, neg_zero]
    change PowerSeries.subst v (Formalism.L2.Th1.C.mvExp (-g.ph) : PowerSeries ℂ_[l]) = _
    rw [Formalism.L2.Th1.C.subst_mvExp hn hv0, hψdef, psiLT, ← PowerSeries.coe_substAlgHom hvs, map_neg]
  have hexp : (Formalism.L2.Th1.C.mvExp phC : PowerSeries ℂ_[l]) =
      V * (PowerSeries.subst hh (Formalism.MainNotions.TaylorLogMetric.ePhi1 g.lam g.abelian₂ C' wq'))⁻¹ := by
    have hn : PowerSeries.constantCoeff (Formalism.L2.Th1.C.mvExp (-ψ) : PowerSeries ℂ_[l]) ≠ 0 := by
      have h1 := Formalism.L2.Th1.C.constantCoeff_mvExp (show MvPowerSeries.constantCoeff (-ψ : PowerSeries ℂ_[l]) = 0 by
        rw [map_neg]; exact (neg_eq_zero.mpr hψ0))
      intro h0
      exact one_ne_zero (h1.symm.trans h0)
    have hinvE : (Formalism.L2.Th1.C.mvExp ψ : PowerSeries ℂ_[l]) = (Formalism.L2.Th1.C.mvExp (-ψ) : PowerSeries ℂ_[l])⁻¹ :=
      (PowerSeries.eq_inv_iff_mul_eq_one hn).mpr (Formalism.L2.Th1.C.mvExp_mul_neg hψ0)
    rw [hsubE, ← hinvE, hVdef]
    exact (Formalism.L2.Th1.C.mvExp_sub_mul hphC0 hψ0).symm
  have hcEq : (((C'.u⁻¹ : ℂ_[l]ˣ) : ℂ_[l])) * (ν * (eLT hLT)⁻¹) = εu * (eLT hLT)⁻¹ := by
    rw [hC', Formalism.L2.KerInert.WeierstrassScaling.scC_mul_uinv, ← hεu]
    field_simp
  refine ⟨G2, G3, E, S2, rfl, rfl, rfl, hR, hnorm,
    ⟨n2, n3, hE1, hth, hNR, cc_beLT hOk hLT hBR hcc0, F0, hF0, tie F0 hF0⟩, ?_⟩
  intro D'
  refine ⟨C', wq', hM, hWq, ?_⟩
  intro N N' r b G hInt
  have key := Formalism.L2.KerInert.WeierstrassScaling.dict_core hp2 D' g.lam g.abelian₂ C' wq' hh hh0 hhI (ν * (eLT hLT)⁻¹) hlog
    phC V hphC0 hV hexp b G hInt
  rw [hcEq] at key
  rw [hphL]
  exact key
end Formalism.L2.KerInert.BeCob
