-- Prove2me | solution 1 for GlobalTheory.StabLineLevi.stab_line_eq_unip_mul_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:30:42.761334+00:00
-- url     : https://prove2.me/submissions/5dec646f-6df0-469d-867b-960244d5e95d

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviTorusElementCm
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
import Theorems.hex_66.hex_4c.Thm_GlobalTheory_StabLineLevi_vmv_mulVec
import Theorems.hex_9f.hex_e7.Thm_GlobalTheory_StabLineLevi_mul_iota
import Theorems.hex_e1.hex_3d.Thm_GlobalTheory_StabLineLevi_proj_x
import Theorems.hex_54.hex_88.Thm_GlobalTheory_StabLineLevi_proj_y
import Theorems.hex_4a.hex_44.Thm_GlobalTheory_StabLineLevi_gram_left
import Theorems.hex_3f.hex_1d.Thm_GlobalTheory_StabLineLevi_gram_right
import Theorems.hex_9d.hex_9c.Thm_GlobalTheory_StabLineLevi_unitary_compress
import Theorems.hex_a8.hex_1c.Thm_GlobalTheory_StabLineLevi_isUnit_det_of_unitary
import Theorems.hex_c4.hex_83.Thm_P2M_GlobalTheory_StabLineLevi_mat_mul__57d837d37687
import Theorems.hex_b3.hex_ea.Thm_P2M_GlobalTheory_StabLineLevi_mat_inv_mul__528731b9cdc9
import Theorems.hex_77.hex_2c.Thm_P2M_GlobalTheory_StabLineLevi_mat_mul_inv__8706fb928015
import Theorems.hex_ca.hex_4b.Thm_GlobalTheory_StabLineLevi_mulVec_inv_of_eigen
import Theorems.hex_fe.hex_34.Thm_GlobalTheory_StabLineLevi_cv_incV
import Theorems.hex_82.hex_a3.Thm_GlobalTheory_StabLineLevi_incM_vecMulVec
import Theorems.hex_b2.hex_f3.Thm_GlobalTheory_StabLineLevi_incV_vecMul
import Theorems.hex_63.hex_1b.Thm_GlobalTheory_StabLineLevi_incM_transpose
import Theorems.hex_a2.hex_07.Thm_GlobalTheory_StabLineLevi_incV_zero
import Theorems.hex_e6.hex_5d.Thm_GlobalTheory_StabLineLevi_incM_add
import Theorems.hex_fd.hex_03.Thm_GlobalTheory_StabLineLevi_incM_sub
import Theorems.hex_2d.hex_59.Thm_GlobalTheory_StabLineLevi_incM_one
import Theorems.hex_1d.hex_48.Thm_GlobalTheory_StabLineLevi_exists_levi_of_proj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_8b.hex_66.Thm_GlobalTheory_CuspBlock_glCast_rfl
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_ca.hex_73.Thm_GlobalTheory_GLDuality_pieceRep_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_59.hex_80.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resL_lagr
import Theorems.hex_b3.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SphericalZero_resR_lagr
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_ed.hex_1f.Thm_GlobalTheory_KFinVec_mem_kFinSub
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_06.hex_73.Thm_GlobalTheory_LeviPlane_fm_inc
import Theorems.hex_44.hex_83.Thm_GlobalTheory_LeviPlane_sigma_invol
import Theorems.hex_8f.hex_b7.Thm_GlobalTheory_LeviTorus_sigma_invol
import Theorems.hex_83.hex_81.Thm_GlobalTheory_LeviTorus_vmv_mulVec
import Theorems.hex_c8.hex_26.Thm_GlobalTheory_LeviUnitary_exists_isLevi
import Theorems.hex_11.hex_f9.Thm_GlobalTheory_LeviUnitary_incM_conj
import Theorems.hex_82.hex_df.Thm_GlobalTheory_LeviUnitary_incM_mul
import Theorems.hex_52.hex_e8.Thm_GlobalTheory_LeviUnitary_incM_mulVec
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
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
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_OddRank_col
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_0e.hex_0c.Thm_GlobalTheory_PeirceDecompositionCut_peirceProjection_apply
import Theorems.hex_95.hex_9a.Thm_GlobalTheory_PlaneFrame_form_skew
import Theorems.hex_64.hex_55.Thm_GlobalTheory_PlaneFrame_frame_dual_gram
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_d4.hex_8e.Thm_GlobalTheory_ThK_exists_isLevi
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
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
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.CuspBlock.glCast_rfl
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.GLDuality.pieceRep_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resL_lagr
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero.resR_lagr
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
attribute [local simp] GlobalTheory.KFinVec.mem_kFinSub
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] GlobalTheory.PeirceDecompositionCut.peirceProjection_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StabLineLevi
open Matrix
namespace GlobalTheory.StabLineLevi
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) {n d₁ : ℕ} (W : Spc F E n) (W₁ : Spc F E d₁) (H' : Plane E n d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ →
    W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ (p : UA σ W.J) (t : (AE F E)ˣ), mat p *ᵥ incV F H'.x = t.1 • incV F H'.x →
    ∃ n ∈ unip σ W H', ∃ m₁ : UA σ W.J, IsLevi (W₁ := W₁) H' t 1 m₁ ∧ ∃ (h₁ : UA σ W₁.J) (m₂ : UA σ W.J),
      IsLevi (W₁ := W₁) H' 1 h₁ m₂ ∧ p = n * m₁ * m₂ := by
  intro F E _ _ _ _ _ σ B n d₁ W W₁ H' r s i₀ i₁ hcm hW hH p t hp
  have hσ : ∀ x, σ (σ x) = x := GlobalTheory.LeviPlane.sigma_invol hcm
  obtain ⟨π, hπι, hdec, hdet⟩ := GlobalTheory.PlaneFrame.frame_dual_gram F E σ B n W r s d₁ W₁ H' i₀ i₁ hcm hW hH
  obtain ⟨m₁, hm₁x, hm₁y, hm₁ι⟩ := GlobalTheory.ThK.exists_isLevi F E σ B n d₁ W W₁ H' r s i₀ i₁ hcm hW hH t
  have hsk := GlobalTheory.PlaneFrame.form_skew hcm hW.skew

  have eιx : H'.ιᵀ *ᵥ (W.J *ᵥ fun i => σ (H'.x i)) = 0 := by
    funext j
    have h := (hH.orth (Pi.single j 1)).1
    rw [Matrix.mulVec_single_one] at h
    rw [Matrix.mulVec_transpose]
    show (W.J *ᵥ fun i => σ (H'.x i)) ⬝ᵥ (fun i => H'.ι i j) = 0
    rw [dotProduct_comm]; exact h
  have eιy : H'.ιᵀ *ᵥ (W.J *ᵥ fun i => σ (H'.y i)) = 0 := by
    funext j
    have h := (hH.orth (Pi.single j 1)).2
    rw [Matrix.mulVec_single_one] at h
    rw [Matrix.mulVec_transpose]
    show (W.J *ᵥ fun i => σ (H'.y i)) ⬝ᵥ (fun i => H'.ι i j) = 0
    rw [dotProduct_comm]; exact h
  have exι : H'.x ᵥ* (W.J * H'.ι.map σ) = 0 := by
    funext j
    have h := (hH.orth (Pi.single j 1)).1
    rw [Matrix.mulVec_single_one] at h
    rw [← vecMul_vecMul]
    show (H'.x ᵥ* W.J) ⬝ᵥ (fun i => σ (H'.ι i j)) = 0
    rw [← dotProduct_mulVec]
    have h2 := hsk H'.x (H'.ι.col j)
    rw [h, map_zero, neg_zero] at h2
    exact h2
  have eyι : H'.y ᵥ* (W.J * H'.ι.map σ) = 0 := by
    funext j
    have h := (hH.orth (Pi.single j 1)).2
    rw [Matrix.mulVec_single_one] at h
    rw [← vecMul_vecMul]
    show (H'.y ᵥ* W.J) ⬝ᵥ (fun i => σ (H'.ι i j)) = 0
    rw [← dotProduct_mulVec]
    have h2 := hsk H'.y (H'.ι.col j)
    rw [h, map_zero, neg_zero] at h2
    exact h2
  have eyx : form σ W.J H'.y H'.x = -1 := by rw [hsk, hH.xy, map_one]

  have hDa : vecMulVec (incV F H'.x) (incM F W.J *ᵥ fun i => (cA σ).toRingHom (incV F H'.y i)) +
      incM F H'.ι * incM F π - vecMulVec (incV F H'.y) (incM F W.J *ᵥ fun i => (cA σ).toRingHom (incV F H'.x i)) = 1 := by
    rw [cv_incV, cv_incV, GlobalTheory.LeviUnitary.incM_mulVec, GlobalTheory.LeviUnitary.incM_mulVec, ← incM_vecMulVec, ← incM_vecMulVec,
      ← GlobalTheory.LeviUnitary.incM_mul, ← incM_add, ← incM_sub, hdec, incM_one]
  have fa : ∀ a b : Fin n → E, incV F a ⬝ᵥ (incM F W.J *ᵥ fun i => (cA σ).toRingHom (incV F b i)) =
      inclR (F := F) (AF F) (form σ W.J a b) := fun a b => GlobalTheory.LeviPlane.fm_inc σ W.J a b
  have hxxa := fa H'.x H'.x
  rw [hH.xx, map_zero] at hxxa
  have hxya := fa H'.x H'.y
  rw [hH.xy, map_one] at hxya
  have hyya := fa H'.y H'.y
  rw [hH.yy, map_zero] at hyya
  have hyxa := fa H'.y H'.x
  rw [eyx, map_neg, map_one] at hyxa
  have hιxa : (incM F H'.ι)ᵀ *ᵥ (incM F W.J *ᵥ fun i => (cA σ).toRingHom (incV F H'.x i)) = 0 := by
    rw [cv_incV, GlobalTheory.LeviUnitary.incM_mulVec, incM_transpose, GlobalTheory.LeviUnitary.incM_mulVec, eιx, incV_zero]
  have hιya : (incM F H'.ι)ᵀ *ᵥ (incM F W.J *ᵥ fun i => (cA σ).toRingHom (incV F H'.y i)) = 0 := by
    rw [cv_incV, GlobalTheory.LeviUnitary.incM_mulVec, incM_transpose, GlobalTheory.LeviUnitary.incM_mulVec, eιy, incV_zero]
  have hxιa : incV F H'.x ᵥ* (incM F W.J * (incM F H'.ι).map (cA σ).toRingHom) = 0 := by
    rw [GlobalTheory.LeviUnitary.incM_conj, ← GlobalTheory.LeviUnitary.incM_mul, incV_vecMul, exι, incV_zero]
  have hyιa : incV F H'.y ᵥ* (incM F W.J * (incM F H'.ι).map (cA σ).toRingHom) = 0 := by
    rw [GlobalTheory.LeviUnitary.incM_conj, ← GlobalTheory.LeviUnitary.incM_mul, incV_vecMul, eyι, incV_zero]
  have hπιa : incM F π * incM F H'.ι = 1 := by rw [← GlobalTheory.LeviUnitary.incM_mul, hπι, incM_one]
  have hgram : (incM F H'.ι)ᵀ * incM F W.J * (incM F H'.ι).map (cA σ).toRingHom = incM F W₁.J := by
    rw [GlobalTheory.LeviUnitary.incM_conj, incM_transpose, ← GlobalTheory.LeviUnitary.incM_mul, ← GlobalTheory.LeviUnitary.incM_mul, hH.gram]
  have hdeta : IsUnit (incM F W₁.J).det := by
    have := hdet.map (inclR (F := F) (AF F))
    rwa [RingHom.map_det] at this
  have hQ : (mat (m₁⁻¹ * p))ᵀ * incM F W.J * (mat (m₁⁻¹ * p)).map (cA σ).toRingHom = incM F W.J := (m₁⁻¹ * p).2
  have hm₁inv : mat m₁⁻¹ *ᵥ incV F H'.x = (t⁻¹).1 • incV F H'.x := mulVec_inv_of_eigen m₁ _ t hm₁x
  have hQx : mat (m₁⁻¹ * p) *ᵥ incV F H'.x = incV F H'.x := by
    rw [mat_mul', ← mulVec_mulVec, hp, mulVec_smul, hm₁inv, smul_smul, Units.mul_inv, one_smul]
  have hAu := unitary_compress hDa hQ hQx hιxa hxιa hxxa
  rw [hgram] at hAu
  have hAdet := isUnit_det_of_unitary hAu hdeta
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr hAdet
  let h₁ : UA σ W₁.J := ⟨u, by
    show (u : Matrix (Fin d₁) (Fin d₁) (AE F E))ᵀ * incM F W₁.J * (u : Matrix (Fin d₁) (Fin d₁) (AE F E)).map (cA σ) = _
    rw [hu]; exact hAu⟩
  have hh₁ : mat h₁ = incM F π * mat (m₁⁻¹ * p) * incM F H'.ι := hu
  have q2 := gram_left hDa hxιa hyιa
  rw [hgram] at q2
  have q3 := gram_right hDa hιxa hιya
  rw [hgram] at q3
  have p4 := proj_x hDa hπιa hxxa hxya
  have p5 := proj_y hDa hπιa hyya hyxa
  obtain ⟨m₂, hm₂x, hm₂y, hm₂ι⟩ := exists_levi_of_proj H' (incM F π) hπιa q2 q3 p4 p5 h₁
  have hdecQ := mul_iota hDa hQ hQx hιxa
  rw [← hh₁] at hdecQ
  obtain ⟨b, hb⟩ : ∃ b, mat (m₁⁻¹ * p) * incM F H'.ι = vecMulVec (incV F H'.x) b + incM F H'.ι * mat h₁ := ⟨_, hdecQ⟩
  have e4 : mat m₁ * incM F H'.ι = incM F H'.ι := by
    rw [hm₁ι]; exact Matrix.mul_one _
  have e1 : mat m₁⁻¹ * incM F H'.ι = incM F H'.ι := by
    calc mat m₁⁻¹ * incM F H'.ι = mat m₁⁻¹ * (mat m₁ * incM F H'.ι) := by rw [e4]
      _ = incM F H'.ι := by rw [← Matrix.mul_assoc, mat_inv_mul', Matrix.one_mul]
  have e2 : mat m₂⁻¹ * incM F H'.ι = incM F H'.ι * mat h₁⁻¹ := by
    calc mat m₂⁻¹ * incM F H'.ι = mat m₂⁻¹ * incM F H'.ι * (mat h₁ * mat h₁⁻¹) := by rw [mat_mul_inv', Matrix.mul_one]
      _ = mat m₂⁻¹ * (mat m₂ * incM F H'.ι) * mat h₁⁻¹ := by rw [hm₂ι]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.mul_assoc (mat m₂⁻¹), mat_inv_mul', Matrix.one_mul]
  have e3 : mat p = mat m₁ * mat (m₁⁻¹ * p) := by rw [mat_mul', ← Matrix.mul_assoc, mat_mul_inv', Matrix.one_mul]
  have hm₂inv : mat m₂⁻¹ *ᵥ incV F H'.x = ((1 : (AE F E)ˣ)⁻¹).1 • incV F H'.x := mulVec_inv_of_eigen m₂ _ 1 hm₂x
  rw [inv_one, Units.val_one, one_smul] at hm₂inv
  have hn : mat (p * m₂⁻¹ * m₁⁻¹) * incM F H'.ι =
      vecMulVec (t.1 • incV F H'.x) (b ᵥ* mat h₁⁻¹) + incM F H'.ι := by
    calc mat (p * m₂⁻¹ * m₁⁻¹) * incM F H'.ι = mat p * (mat m₂⁻¹ * (mat m₁⁻¹ * incM F H'.ι)) := by
          rw [mat_mul', mat_mul']; simp only [Matrix.mul_assoc]
      _ = mat m₁ * (mat (m₁⁻¹ * p) * incM F H'.ι) * mat h₁⁻¹ := by rw [e1, e2, e3]; simp only [Matrix.mul_assoc]
      _ = mat m₁ * (vecMulVec (incV F H'.x) b + incM F H'.ι * mat h₁) * mat h₁⁻¹ := by rw [hb]
      _ = vecMulVec (mat m₁ *ᵥ incV F H'.x) (b ᵥ* mat h₁⁻¹) + mat m₁ * incM F H'.ι * (mat h₁ * mat h₁⁻¹) := by
          rw [Matrix.mul_add, Matrix.add_mul, mul_vecMulVec, vecMulVec_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hm₁x, e4, mat_mul_inv', Matrix.mul_one]
  refine ⟨p * m₂⁻¹ * m₁⁻¹, Subgroup.subset_closure ⟨?_, ?_⟩, m₁, ⟨hm₁x, hm₁y, hm₁ι⟩, h₁, m₂, ⟨hm₂x, hm₂y, hm₂ι⟩,
    by group⟩
  · rw [mat_mul', mat_mul', ← mulVec_mulVec, hm₁inv, mulVec_smul, ← mulVec_mulVec, hm₂inv, hp, smul_smul,
      Units.inv_mul, one_smul]
  · intro z
    refine ⟨((b ᵥ* mat h₁⁻¹) ⬝ᵥ z) * t.1, ?_⟩
    rw [mulVec_mulVec, hn, add_mulVec, vmv_mulVec, smul_smul, add_comm]
end GlobalTheory.StabLineLevi
