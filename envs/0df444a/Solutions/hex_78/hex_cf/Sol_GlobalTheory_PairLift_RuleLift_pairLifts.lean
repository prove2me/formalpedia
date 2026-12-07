-- Prove2me | solution 1 for GlobalTheory.PairLift.RuleLift.pairLifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:19:58.25363+00:00
-- url     : https://prove2.me/submissions/72376fd4-b0be-4682-8b18-3ea39d0d13d4

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_46.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralForm
import Definitions.hex_2a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsOfThetaDatumInjective
import Definitions.hex_b6.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtYAndItYOfPair
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_19.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonzeroFockVacuumOfNonzeroThetaFunction
import Definitions.hex_1f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairThetaLiftFactorsThroughIntertwiner
import Theorems.hex_a2.hex_8b.Thm_GlobalTheory_PairLift_RuleLift_exists_local
import Theorems.hex_79.hex_88.Thm_GlobalTheory_PairLift_RuleLift_exists_mult
import Theorems.hex_ef.hex_c4.Thm_GlobalTheory_PairLift_RuleLift_compact_transfer
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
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
import Theorems.hex_c1.hex_db.Thm_Formalism_IndefR_Mult_mem_multT
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_dd.hex_6d.Thm_GlobalTheory_Chain_CuspGrowSpace_isCuspGrow_of_mem_span
import Theorems.hex_68.hex_f8.Thm_GlobalTheory_Chain_InnerSteps_theta_pureTensorO
import Theorems.hex_2a.hex_aa.Thm_GlobalTheory_Chain_IoLift_AvgLift_liftInt_eq_sum_average
import Theorems.hex_6e.hex_60.Thm_GlobalTheory_Chain_IoLift_FockOrbit_CoefCont_add
import Theorems.hex_28.hex_f1.Thm_GlobalTheory_Chain_IoLift_FockOrbit_CoefCont_smul
import Theorems.hex_3f.hex_74.Thm_GlobalTheory_Chain_IoLift_FockOrbit_fock_orbit_coefFam
import Theorems.hex_91.hex_a6.Thm_GlobalTheory_Chain_IoLift_apply_kMean
import Theorems.hex_17.hex_0a.Thm_GlobalTheory_Chain_IoLift_elt_one
import Theorems.hex_81.hex_cf.Thm_GlobalTheory_Chain_IoLift_exists_local
import Theorems.hex_a5.hex_3f.Thm_GlobalTheory_Chain_IoLift_exists_mult
import Theorems.hex_08.hex_60.Thm_GlobalTheory_Chain_IoLift_exists_trilinear
import Theorems.hex_99.hex_74.Thm_GlobalTheory_Chain_IoLift_it_eq_sum_kMean
import Theorems.hex_61.hex_57.Thm_GlobalTheory_Chain_IoLift_kMean_mem_kFin_of_coefFam
import Theorems.hex_25.hex_25.Thm_GlobalTheory_Chain_IoLift_mem_span_of_average
import Theorems.hex_e5.hex_05.Thm_GlobalTheory_Chain_RealIt_SubstDeg_totalDegree_subst_le
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_9a.hex_3e.Thm_GlobalTheory_FockInj_ptOf_injective
import Theorems.hex_ec.hex_f6.Thm_GlobalTheory_FockSeq_diag_apply
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_a7.hex_8e.Thm_GlobalTheory_Grow_UnifModGrowth_growth
import Theorems.hex_7a.hex_a5.Thm_GlobalTheory_Harm_dotPairing_apply
import Theorems.hex_0e.hex_86.Thm_GlobalTheory_Harm_letterEquiv_symm_xVar
import Theorems.hex_7b.hex_4b.Thm_GlobalTheory_Harm_letterEquiv_symm_yVar
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_3b.hex_42.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_maxCpt_subset
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin
import Theorems.hex_f5.hex_13.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RapidDecayLift_LiftLaws_derT_add
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_f8.hex_ef.Thm_GlobalTheory_JointHarm_length_negList
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_JointHarm_length_posList
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_1d.Thm_GlobalTheory_Mem_AutSpace_linOnSm_Rder
import Theorems.hex_95.hex_01.Thm_GlobalTheory_Mem_VacReal_ptF_zero
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_MultGelf_rder_apply
import Theorems.hex_d0.hex_b9.Thm_GlobalTheory_MultMem_mem_mult_iff
import Theorems.hex_c6.hex_4c.Thm_GlobalTheory_MultilinearContraction_contractMultilinear_apply
import Theorems.hex_9b.hex_66.Thm_GlobalTheory_MultilinearContraction_contract_tprod
import Theorems.hex_bd.hex_62.Thm_GlobalTheory_MultilinearContraction_prodForm_tprod
import Theorems.hex_3a.hex_a6.Thm_GlobalTheory_MultilinearContraction_prodMultilinear_apply
import Theorems.hex_cb.hex_09.Thm_GlobalTheory_PairingTensor_contrL_tmul
import Theorems.hex_9b.hex_4a.Thm_GlobalTheory_PairingTensor_contrR_tmul
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_ef.hex_60.Thm_GlobalTheory_formPairMatrix_apply
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_innerFormLeft_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_34.hex_f0.Thm_GlobalTheory_pairingMatrix_apply
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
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
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_a5.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_FD_MinimumGrowthBounds_growth
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_5f.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_I2_TorusAtDataPf_proj
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
import Theorems.hex_05.hex_d6.Thm_UpperTheory_MU_aut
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
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.Capelli.polar_apply
attribute [local simp] GlobalTheory.FockSeq.diag_apply
attribute [local simp] GlobalTheory.Harm.dotPairing_apply
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_xVar
attribute [local simp] GlobalTheory.Harm.letterEquiv_symm_yVar
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.JointHarm.length_negList
attribute [local simp] GlobalTheory.JointHarm.length_posList
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.MultilinearContraction.contractMultilinear_apply
attribute [local simp] GlobalTheory.MultilinearContraction.contract_tprod
attribute [local simp] GlobalTheory.MultilinearContraction.prodForm_tprod
attribute [local simp] GlobalTheory.MultilinearContraction.prodMultilinear_apply
attribute [local simp] GlobalTheory.PairingTensor.contrL_tmul
attribute [local simp] GlobalTheory.PairingTensor.contrR_tmul
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.formPairMatrix_apply
attribute [local simp] GlobalTheory.innerFormLeft_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.pairingMatrix_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid GlobalTheory.Chain.RealIt GlobalTheory.Chain.IoLift
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators GlobalTheory.IndefiniteRowSideFullHecke.BarMatrix GlobalTheory.PointAtPlaceHom
open GlobalTheory GlobalTheory.PairLift GlobalTheory.PairLift.RuleLift
variable {D : D7}
variable {V W : HSp D} {S S' : D.what₂.Tau → SPar}
variable {M : DSModel V S} {M' : DSModel W S'}
set_option maxHeartbeats 1000000
namespace GlobalTheory.PairLift.RuleLift
theorem _root_.solution (D : D7) (X : ProvA) (hI : Inputs D X) (hC : CuspAll D X) : PairLifts D X := by
  intro S S' aS aT hR V W M M' θ ψ hθ ω hω f₀ It hf₀ hIt ν 𝓕 hν h𝓕 f hf F hF
  obtain ⟨χS, χT, hω', he⟩ := hω
  by_cases hf0 : f = 0
  · subst hf0
    have e : ∀ p, ptOf ψ θ M M' 0 p = 0 := fun p => GlobalTheory.Mem.VacReal.ptF_zero ψ θ (Fr.ofModel M) (Fr.ofModel M') p
    refine ⟨0, zero_mem _, fun p v g => ?_⟩
    simp only [e, thetaKO, map_zero, Pi.zero_apply, zero_mul, integral_zero, LinearMap.zero_apply]
    exact ⟨integrableOn_zero, trivial⟩
  have hvf : IsVacVec ψ θ M M' f := ⟨hf.1, hf0, hf.2⟩
  have key := fun τ => exists_local hI.chosen hI.hc hI.bridge M M' τ (hR τ)
  choose hs a a' ha ha' hirr hker using key
  have h : KSm M := fun τ => (hs τ).1
  have h' : KSm M' := fun τ => (hs τ).2
  have hv := fun τ => hI.vacChar V W _ _ M M' θ ψ χS χT ω f τ _ _ hθ hω' (he τ).1 (he τ).2 hvf
  have hv₀ := fun τ => hI.vacChar V W _ _ M M' θ ψ χS χT ω f₀ τ _ _ hθ hω' (he τ).1 (he τ).2 hf₀
  have hpt : ∀ P, IsThetaFunO ψ V W (ptOf ψ θ M M' f P) := fun P =>
    GlobalTheory.Chain.InnerSteps.theta_pureTensorO hω'.std hθ _ _ _ _ hf.1 P
  have hinj₀ := GlobalTheory.FockInj.ptOf_injective D V W S S' ψ θ M M' f₀ hω'.std hθ hf₀
  have L := hI.laws V W θ ψ χS χT ω hθ hω' ν 𝓕 hν h𝓕
  have hcusp := hC S S' aS aT hR V W M M' θ ψ hθ ω ⟨χS, χT, hω', he⟩ ν 𝓕 hν h𝓕
  let pt : PolF D W.rank V.rank →ₗ[ℂ] (WO V W → ℂ) := pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') f
  have hp : ptOf ψ θ M M' f = pt := rfl
  let pt₀ : PolF D W.rank V.rank →ₗ[ℂ] (WO V W → ℂ) := pureTensorO ψ θ V W (cart M) (cart M') (onb M) (onb M') f₀
  have hp₀ : ptOf ψ θ M M' f₀ = pt₀ := rfl
  have hS : ∀ τ, ∀ X ∈ lieAt V τ, ∀ φ z, HasDerivAt (fun t : ℝ => ω (oneP θ V τ X t, 1) (pt φ) z)
      (pt (srcOp M M' τ (aT τ) X φ) z) 0 := fun τ X hX φ z => by
    have := (hv τ).2.2.1 X hX φ z
    simpa [hp, srcOp, sub_eq_add_neg] using this
  have hT : ∀ τ, ∀ X ∈ lieAt W τ, ∀ φ z, HasDerivAt (fun t : ℝ => ω (1, oneP θ W τ X t) (pt φ) z)
      (pt (tgtOp M M' τ (aS τ) X φ) z) 0 := fun τ X hX φ z => (hv τ).2.2.2 X hX φ z
  have hS₀ : ∀ τ, ∀ X ∈ lieAt V τ, ∀ φ z, HasDerivAt (fun t : ℝ => ω (oneP θ V τ X t, 1) (pt₀ φ) z)
      (pt₀ (srcOp M M' τ (aT τ) X φ) z) 0 := fun τ X hX φ z => by
    have := (hv₀ τ).2.2.1 X hX φ z
    simpa [hp₀, srcOp, sub_eq_add_neg] using this
  have hT₀ : ∀ τ, ∀ X ∈ lieAt W τ, ∀ φ z, HasDerivAt (fun t : ℝ => ω (1, oneP θ W τ X t) (pt₀ φ) z)
      (pt₀ (tgtOp M M' τ (aS τ) X φ) z) 0 := fun τ X hX φ z => (hv₀ τ).2.2.2 X hX φ z
  let C := MultT θ M' ∅ 1
  have hM : ∀ F : C, IsMultMap θ M' ∅ 1 (PiTensorProduct.lift.symm (F : SmT M' →ₗ[ℂ] (GA D W → ℂ))) := fun F =>
    (GlobalTheory.MultMem.mem_mult_iff _ _ _ _ _ _ _ _).1 ((mem_multT _ _ _ _ _).1 F.2)
  have hint : ∀ F : C, ∀ φ v g, IntegrableOn
      (fun h => thetaKO ω g h (pt φ) * (F : SmT M' →ₗ[ℂ] (GA D W → ℂ)) v h) 𝓕 ν := fun F φ v g => by
    induction v using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      have := (L.integ _ _ (hpt φ) ⟨(hM F).aut v, (hM F).cusp v⟩ g 1).const_mul r
      refine this.congr (Filter.Eventually.of_forall fun x => ?_)
      beta_reduce
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, rTr, mul_one]
      rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, mul_add]; exact hx.add hy
  obtain ⟨B, hB⟩ := exists_trilinear ν 𝓕 (fun g h => LinearMap.proj 0 ∘ₗ ω (g, h)) pt C hint
  replace hB : ∀ φ v F, B φ v F =
      GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.lift ω ν 𝓕 (pt φ) ((F : SmT M' →ₗ[ℂ] (GA D W → ℂ)) v) := hB
  have hshift : ∀ (κ : GA D V) s F, rTr V κ (GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.lift ω ν 𝓕 s F) =
      GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.lift ω ν 𝓕 (ω (κ, 1) s) F := fun κ s F => funext fun g => by
    unfold rTr GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.lift Lift.liftInt thetaKO
    congr 1; funext h
    rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one]
  let Fc : C := ⟨F, hF⟩
  let BF : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] (GA D V → ℂ) := B.compr₂ (LinearMap.applyₗ Fc)
  have hBF : ∀ φ v, BF φ v = GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.lift ω ν 𝓕 (pt φ) (F v) := fun φ v => hB φ v Fc
  have hcl : ∀ v : M'.Vec, IsAutFunSm θ W (F (PiTensorProduct.tprod ℂ v)) ∧
      IsCuspFun W (F (PiTensorProduct.tprod ℂ v)) := fun v => ⟨(hM Fc).aut v, (hM Fc).cusp v⟩
  have hBg : ∀ φ v, IsCuspGrow θ V (BF φ v) := fun φ v => by
    refine GlobalTheory.Chain.CuspGrowSpace.isCuspGrow_of_mem_span D θ V _ ?_
    induction v using PiTensorProduct.induction_on with
    | smul_tprod r v =>
      rw [map_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [hBF]
      exact ⟨L.aut _ _ (hpt φ) (hcl v), L.smooth _ _ (hpt φ) (hcl v), hcusp _ hF _ _ (hpt φ),
        L.growth _ _ (hpt φ) (hcl v)⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  let G : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] (SmT M × (GA D V → ℂ)) :=
    (LinearMap.prodEquiv ℂ).toLinearMap ∘ₗ It.prod BF
  have hGe : ∀ φ v, G φ v = (It φ v, BF φ v) := fun _ _ => rfl
  have hav := mem_span_of_average G h' fun τ φ v => by
    obtain ⟨n, φs, c, hc, hφ₀⟩ := GlobalTheory.Chain.IoLift.FockOrbit.fock_orbit_coefFam D V W _ _ M M' θ ψ ω f₀ τ _ _ hθ hinj₀
      (hv₀ τ).2.1 φ
    have hφ : ∀ k, ω (1, elt θ M' τ (Formalism.REAL.toMK k)) (ptOf ψ θ M M' f φ) =
        ptOf ψ θ M M' f (∑ i, c i k • φs i) := fun k => by
      have := compact_transfer hinj₀ (hv τ).2.1 (hv₀ τ).2.1 (h := 1) ⟨one_mem _, by rw [Matrix.one_mul, Matrix.mul_one]⟩
        k.2 (φ := φ) (by rw [GlobalTheory.Chain.IoLift.elt_one hθ]; exact hφ₀ k)
      rwa [GlobalTheory.Chain.IoLift.elt_one hθ] at this
    have hk := GlobalTheory.Chain.IoLift.kMean_mem_kFin_of_coefFam D W _ M' τ n c hc (v τ)
    refine ⟨n, φs, fun i => ⟨_, h' τ (hk i)⟩, hk, Prod.ext ?_ ?_⟩
    · rw [Prod.fst_sum]
      exact GlobalTheory.Chain.IoLift.it_eq_sum_kMean D V W _ _ M M' θ ω _ It hIt τ n c φ φs v _ hc.1 hφ₀ fun _ => rfl
    · rw [Prod.snd_sum]
      funext g
      simp only [hGe, hBF, Finset.sum_apply]
      refine GlobalTheory.Chain.IoLift.AvgLift.liftInt_eq_sum_average D V W _ M' θ ψ χS χT ω ν 𝓕 hθ hω' hν h𝓕 τ n c _ _ _ _ hc.1
        (hpt φ) (fun κ => ?_) (hcl v).1.toIsAutFun (fun i x => apply_kMean (hM Fc) τ (hc.1 i) v _ rfl x) g
        (hint Fc _ _ g) fun i => hint Fc _ _ g
      rw [hφ, hp]
      simp only [map_sum, map_smul]
  obtain ⟨u, hu, hue⟩ := GlobalTheory.PairLift.RuleLift.exists_mult hI.ext.1 hI.decay hθ h h' ha ha' hirr hker It BF
    (J := ∅) (χ := 1)
    (by
      by_contra hn
      refine hIt.ne (LinearMap.ext₂ fun φ v => ?_)
      refine (Submodule.span_le (p := LinearMap.ker (LinearMap.fst ℂ _ _))).2 ?_ (hav φ v)
      rintro _ ⟨φ, y, rfl⟩
      exact by_contra fun h => hn ⟨φ, y, h⟩)
    (fun τ φ κ hκ => by
      obtain ⟨x, y, -, -, hc⟩ := (hv₀ τ).2.1
      have this₀ := hc _ hκ 1 ⟨one_mem _, by rw [Matrix.one_mul, Matrix.mul_one]⟩ φ
      rw [hp₀, ← map_smul, ← hp₀] at this₀
      have this := compact_transfer hinj₀ (hv τ).2.1 (hv₀ τ).2.1 hκ ⟨one_mem _, by rw [Matrix.one_mul, Matrix.mul_one]⟩
        this₀
      have hd := (Matrix.isUnit_iff_isUnit_det _).1 (M.fr_unit τ)
      rw [GlobalTheory.Chain.IoLift.elt_one hθ, hp₀, elt, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hd,
        Matrix.nonsing_inv_mul_cancel_right _ _ hd] at this₀
      rw [GlobalTheory.Chain.IoLift.elt_one hθ, hp, elt, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hd,
        Matrix.nonsing_inv_mul_cancel_right _ _ hd] at this
      exact ⟨_, (MvPolynomial.totalDegree_smul_le _ _).trans (SubstDeg.totalDegree_subst_le _ _ _ _ _ _ _ _ _), fun v =>
        ⟨hIt.eqK τ κ (GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.maxCpt_subset M τ hκ) φ _ this₀.symm v, by rw [hBF, hBF, hshift, this]⟩⟩)
    (fun τ X hX φ v => hIt.eqg τ X hX φ _ (hS₀ τ X hX φ) v)
    (fun τ Y hY φ v v' hd => hIt.invg τ Y hY φ _ v v' (hT₀ τ Y hY φ) hd) hBg
    (fun τ X hX φ v => by
      induction v using PiTensorProduct.induction_on with
      | smul_tprod r v =>
        rw [map_smul, map_smul, (GlobalTheory.Mem.AutSpace.linOnSm_Rder hX).smul, hBF, hBF,
          L.derS (pt φ) _ (hpt φ) (hcl v) τ X hX]
        congr 2
        exact funext fun z => (hS τ X hX φ z).deriv.symm
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy, (GlobalTheory.Mem.AutSpace.linOnSm_Rder hX).add _ (hBg _ _).2.1 _ (hBg _ _).2.1])
    (fun τ Y hY φ v w hw => by
      have e1 := GlobalTheory.MultGelf.rder_apply (hM Fc) τ v hY (v τ) w hw
      rw [Function.update_eq_self] at e1
      have e2 : GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.dOmT θ ω τ Y (pt φ) = pt (tgtOp M M' τ (aS τ) Y φ) :=
        funext fun z => (hT τ Y hY φ z).deriv
      funext g
      have := L.derT_add (hpt φ) (hcl v) τ hY g
      rw [hp, e2, add_comm] at this
      rw [Pi.add_apply, hBF, hBF]
      exact (congrArg (fun A => _ + GlobalTheory.IndefiniteRowSideFullHecke.RapidDecayLift.lift ω ν 𝓕 (pt φ) A g) e1).symm.trans this)
    fun φ v κ hκ g => absurd hκ (Set.notMem_empty κ)
  have hall : ∀ φ v, u (It φ v) = BF φ v := fun φ v => sub_eq_zero.1 (by
    refine (Submodule.span_le (p := LinearMap.ker (u ∘ₗ LinearMap.fst ℂ _ _ - LinearMap.snd ℂ _ _))).2 ?_ (hav φ v)
    rintro _ ⟨φ, y, rfl⟩
    exact sub_eq_zero.2 (hue φ y))
  refine ⟨u, hu, fun p v g => ⟨hint Fc p v g, ?_⟩⟩
  rw [hall, hBF]
  rfl
end GlobalTheory.PairLift.RuleLift
