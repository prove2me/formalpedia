-- Prove2me | solution 1 for UpperTheory.V.Lit.JL.dsAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:24:32.878529+00:00
-- url     : https://prove2.me/submissions/f884ae45-5a5b-45b5-9775-52eeef26f77c

import Definitions.hex_98.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_LocF
import Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
import Definitions.hex_5a.hex_89.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CompositionMem
import Definitions.hex_3f.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_JacquetLanglandsLattices_GeneratedStableUnderW
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_52.hex_a3.Thm_GlobalTheory_CapAdInv_rt_Eop
import Theorems.hex_4a.hex_59.Thm_GlobalTheory_CoeffExt_funCoord_apply
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_1e.hex_95.Thm_GlobalTheory_CuspRep_Eop_comm
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_CuspRep_glRel_Eop
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_30.hex_79.Thm_GlobalTheory_CuspRep_lie_rt_fin
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_f9.hex_ca.Thm_GlobalTheory_GalOfCusp_compNorm_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_25.hex_00.Thm_GlobalTheory_IsSaturatedSubmodule_smul_mem_iff
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_9f.hex_dc.Thm_GlobalTheory_MemLoc_FrobLaws_exists_ext
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_d7.hex_f5.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_sq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_a0.hex_2b.Thm_PI_PrimeLogOverPWork_u3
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
import Theorems.hex_eb.hex_6f.Thm_UpperTheory_Reformulated_B_CompositionMem_comp_mem
import Theorems.hex_26.hex_d4.Thm_UpperTheory_V_TR_Cen_rt_Eop
import Theorems.hex_f5.hex_36.Thm_UpperTheory_V_TR_CuspSub_IsLocComp_congr
import Theorems.hex_a4.hex_e6.Thm_UpperTheory_V_TR_Eop_comm
import Theorems.hex_62.hex_43.Thm_UpperTheory_V_TR_expU_val
import Theorems.hex_65.hex_8a.Thm_UpperTheory_V_TR_glRel_Eop
import Theorems.hex_ca.hex_9a.Thm_UpperTheory_V_TR_lie_rt_fin
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
attribute [local simp] GlobalTheory.CoeffExt.funCoord_apply
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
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
attribute [local simp] GlobalTheory.GalOfCusp.compNorm_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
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
attribute [local simp] UpperTheory.V.TR.expU_val


section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.BasicNotions MeasureTheory GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.JL
namespace UpperTheory.V.Lit.JL.DiscreteSeriesWeights
section Abstract
variable {M : Type} [AddCommGroup M] [Module ℂ M]
private theorem comp_mem {ι : Type} (W : Module.End ℂ M) (μ : ι → ℂ) (hμ : Function.Injective μ) (Y : Submodule ℂ M)
    (hY : ∀ y ∈ Y, W y ∈ Y) (s : Finset ι) :
    ∀ x : ι → M, (∀ j, W (x j) = μ j • x j) → ∑ j ∈ s, x j ∈ Y → ∀ j ∈ s, x j ∈ Y :=
  _root_.UpperTheory.Reformulated.B.CompositionMem.comp_mem W μ hμ Y hY s
variable {V : Submodule ℂ M} {W : Module.End ℂ M} {X : ℤˣ → Module.End ℂ M} {k : ℕ}
private theorem sq_sign (s : ℤˣ) : ((s : ℤ) : ℂ) * ((s : ℤ) : ℂ) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp
private theorem wt (h : Rel W X) {s : ℤˣ} {u : M} (hu : u ∈ ext V W X k s) (n : ℕ) :
    W ((X s ^ n) u) = (((s : ℤ) : ℂ) * Complex.I * (k + 2 + 2 * n)) • (X s ^ n) u := by
  induction n with
  | zero => simpa using hu.2.1
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, h.wx, ih, map_smul, ← add_smul]
    congr 1
    push_cast
    ring
private theorem down (h : Rel W X) {s : ℤˣ} {u : M} (hu : u ∈ ext V W X k s) (n : ℕ) :
    X (-s) ((X s ^ (n + 1)) u) = (-4 * ((n : ℂ) + 1) * (k + 2 + n)) • (X s ^ n) u := by
  induction n with
  | zero =>
    rw [zero_add, pow_one, h.xx, hu.2.2, hu.2.1, map_zero, zero_add, smul_smul, pow_zero, Module.End.one_apply]
    congr 1
    push_cast
    linear_combination (4 * ((k : ℂ) + 2) * Complex.I ^ 2) * sq_sign s + 4 * ((k : ℂ) + 2) * Complex.I_sq
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, h.xx, ih, wt h hu, map_smul, smul_smul, ← Module.End.mul_apply, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    linear_combination (4 * ((k : ℂ) + 2 + 2 * (n + 1)) * Complex.I ^ 2) * sq_sign s + 4 * ((k : ℂ) + 2 + 2 * (n + 1)) * Complex.I_sq
private theorem extract (h : Rel W X) {s : ℤˣ} {u : M} (hu : u ∈ ext V W X k s) (Y : Submodule ℂ M)
    (hY : ∀ y ∈ Y, X (-s) y ∈ Y) (n : ℕ) (hn : (X s ^ n) u ∈ Y) : u ∈ Y := by
  induction n with
  | zero => exact hn
  | succ n ih =>
    have h1 := hY _ hn
    rw [down h hu] at h1
    refine ih ((Y.smul_mem_iff (mul_ne_zero (mul_ne_zero (by norm_num) ?_) ?_)).1 h1) <;> norm_cast <;> omega
private theorem mem_gen {s : ℤˣ} {u : M} (hu : u ∈ ext V W X k s) (n : ℕ) : (X s ^ n) u ∈ gen V W X k :=
  Submodule.mem_iSup_of_mem (s, n) ⟨u, hu, rfl⟩
private theorem gen_stable (T : Module.End ℂ M) (Y : Submodule ℂ M)
    (hT : ∀ s n, ∀ u ∈ ext V W X k s, T ((X s ^ n) u) ∈ Y) : ∀ x ∈ gen V W X k, T x ∈ Y := by
  have : gen V W X k ≤ Y.comap T := iSup_le fun p => by
    rintro _ ⟨u, hu, rfl⟩
    exact hT _ _ u hu
  exact this
private theorem gen_le (hV : ∀ s, ∀ x ∈ V, X s x ∈ V) : gen V W X k ≤ V :=
  gen_stable 1 V fun s n u hu => by
    induction n with
    | zero => exact hu.1
    | succ n ih => rw [pow_succ']; exact hV _ _ ih
private theorem generated_stable_under_W (h : Rel W X) : ∀ x ∈ gen V W X k, W x ∈ gen V W X k :=
  gen_stable _ _ fun s n u hu => by
    rw [wt h hu]
    exact Submodule.smul_mem _ _ (mem_gen hu n)
private theorem gen_X (h : Rel W X) (t : ℤˣ) : ∀ x ∈ gen V W X k, X t x ∈ gen V W X k :=
  gen_stable _ _ fun s n u hu => by
    by_cases e : t = s
    · subst e
      rw [← Module.End.mul_apply, ← pow_succ']
      exact mem_gen hu _
    · have e' : t = -s := Int.units_ne_iff_eq_neg.1 e
      subst e'
      cases n with
      | zero => rw [pow_zero, Module.End.one_apply, hu.2.2]; exact Submodule.zero_mem _
      | succ n => rw [down h hu]; exact Submodule.smul_mem _ _ (mem_gen hu n)
private theorem Nor.of_comm {T : Module.End ℂ M} (h0 : ∀ x ∈ V, T x ∈ V) (h1 : ∀ x, T (W x) = W (T x))
    (h2 : ∀ s x, T (X s x) = X s (T x)) : Nor V W X T 1 :=
  ⟨h0, by simpa using h1, fun s => ⟨1, one_ne_zero, by simpa using h2 s⟩⟩
private theorem Nor.ext_mem {T : Module.End ℂ M} {d : ℤˣ} (hT : Nor V W X T d) {s : ℤˣ} {u : M} (hu : u ∈ ext V W X k s) :
    T u ∈ ext V W X k (d * s) := by
  refine ⟨hT.mem _ hu.1, ?_, ?_⟩
  · have h := congrArg (((d : ℤ) : ℂ) • ·) (hT.tw u)
    simp only [smul_smul, sq_sign, one_smul, hu.2.1, map_smul] at h
    rw [← h]
    congr 1
    push_cast
    ring
  · obtain ⟨c, hc, h⟩ := hT.tx (-s)
    have h1 := h u
    rw [hu.2.2, map_zero, mul_neg] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left hc
private theorem Nor.gen_mem {T : Module.End ℂ M} {d : ℤˣ} (hT : Nor V W X T d) : ∀ x ∈ gen V W X k, T x ∈ gen V W X k :=
  gen_stable _ _ fun s n u hu => by
    obtain ⟨c, -, h⟩ := hT.tx s
    have e : T ((X s ^ n) u) = c ^ n • (X (d * s) ^ n) (T u) := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Module.End.mul_apply, h, ih, map_smul, smul_smul, pow_succ', pow_succ', Module.End.mul_apply]
    rw [e]
    exact Submodule.smul_mem _ _ (mem_gen (hT.ext_mem hu) n)
private theorem exists_ext (h : Rel W X) (Y : Submodule ℂ M) (hW : ∀ y ∈ Y, W y ∈ Y) (hX : ∀ s, ∀ y ∈ Y, X s y ∈ Y)
    {x : M} (hx : x ∈ gen V W X k) (hxY : x ∈ Y) (h0 : x ≠ 0) : ∃ s, ∃ u ∈ ext V W X k s, u ∈ Y ∧ u ≠ 0 := by
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hx
  have hinj : Function.Injective fun p : ℤˣ × ℕ => ((p.1 : ℤ) : ℂ) * Complex.I * (k + 2 + 2 * p.2) := by
    rintro ⟨s, n⟩ ⟨t, l⟩ e
    have e1 : ((s : ℤ) : ℂ) * (k + 2 + 2 * n) = ((t : ℤ) : ℂ) * (k + 2 + 2 * l) :=
      mul_left_cancel₀ Complex.I_ne_zero (by linear_combination e)
    have e2 : (s : ℤ) * (k + 2 + 2 * n) = (t : ℤ) * (k + 2 + 2 * l) := by exact_mod_cast e1
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;> simp at e2 ⊢ <;> omega
  have hc := comp_mem W _ hinj Y hW f.support f (fun p => by
    obtain ⟨u, hu, e⟩ := hf p
    rw [← e]
    exact wt h hu _) hxY
  obtain ⟨p, hp, hp0⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨u, hu, e⟩ := hf p
  refine ⟨p.1, u, hu, extract h hu Y (hX _) p.2 (e ▸ hc p hp), fun e0 => hp0 ?_⟩
  rw [← e, e0, map_zero]
end Abstract
section Units
variable {M : Type} [AddCommGroup M] [Module ℂ M]
private theorem wOp_apply (E : Fin 2 → Fin 2 → Module.End ℂ M) (x : M) : wOp E x = E 0 1 x - E 1 0 x := rfl
private theorem xOp_apply (E : Fin 2 → Fin 2 → Module.End ℂ M) (s : ℤˣ) (x : M) :
    xOp E s x = E 0 0 x - E 1 1 x + (((s : ℤ) : ℂ) * Complex.I) • (E 0 1 x + E 1 0 x) := rfl
private theorem rel_of (E : Fin 2 → Fin 2 → Module.End ℂ M) (h : Formalism.REAL.GlRel E) : Rel (wOp E) (xOp E) := by
  have g : ∀ i j k l x, E i j (E k l x) = E k l (E i j x) + ((if j = k then E i l else 0) - (if l = i then E k j else 0)) x :=
    fun i j k l x => sub_eq_iff_eq_add'.1 (LinearMap.congr_fun (h i j k l) x)
  have a : ∀ x, E 0 0 (E 0 1 x) = E 0 1 (E 0 0 x) + E 0 1 x := fun x => by simpa using g 0 0 0 1 x
  have b : ∀ x, E 1 1 (E 0 1 x) = E 0 1 (E 1 1 x) + -E 0 1 x := fun x => by simpa using g 1 1 0 1 x
  have c : ∀ x, E 0 0 (E 1 0 x) = E 1 0 (E 0 0 x) + -E 1 0 x := fun x => by simpa using g 0 0 1 0 x
  have d : ∀ x, E 1 1 (E 1 0 x) = E 1 0 (E 1 1 x) + E 1 0 x := fun x => by simpa using g 1 1 1 0 x
  have e : ∀ x, E 0 1 (E 1 0 x) = E 1 0 (E 0 1 x) + (E 0 0 x - E 1 1 x) := fun x => by simpa using g 0 1 1 0 x
  have f : ∀ x, E 1 1 (E 0 0 x) = E 0 0 (E 1 1 x) := fun x => by simpa using g 1 1 0 0 x
  refine ⟨fun s x => ?_, fun s x => ?_⟩
  · simp only [wOp_apply, xOp_apply, map_add, map_sub, map_smul, a, b, c, d, e, f]
    rcases Int.units_eq_one_or s with rfl | rfl <;> match_scalars <;> push_cast <;> ring_nf <;> simp
  · simp only [wOp_apply, xOp_apply, map_add, map_sub, map_smul, a, b, c, d, e, f]
    rcases Int.units_eq_one_or s with rfl | rfl <;> match_scalars <;> push_cast <;> ring_nf <;> simp
private theorem nor_of (E : Fin 2 → Fin 2 → Module.End ℂ M) (V : Submodule ℂ M) (T : Module.End ℂ M) (hV : ∀ x ∈ V, T x ∈ V)
    (P : Fin 2 → Fin 2 → ℂ) (hT : ∀ i j x, T (E i j x) = ∑ k, ∑ l, (P k i * P l j) • E k l (T x)) (d : ℤˣ)
    (h1 : P 0 0 ^ 2 + P 0 1 ^ 2 = 1) (h2 : P 1 0 = -((d : ℤ) : ℂ) * P 0 1) (h3 : P 1 1 = ((d : ℤ) : ℂ) * P 0 0) :
    Nor V (wOp E) (xOp E) T d := by
  refine ⟨hV, fun x => ?_, fun s => ⟨(P 0 0 + ((s : ℤ) : ℂ) * Complex.I * P 0 1) ^ 2, pow_ne_zero _ fun e => ?_, fun x => ?_⟩⟩
  · simp only [wOp_apply, map_sub, hT, Fin.sum_univ_two, h2, h3]
    match_scalars
    · ring
    · linear_combination ((d : ℤ) : ℂ) * h1
    · linear_combination -((d : ℤ) : ℂ) * h1
    · ring
  · have hs := sq_sign s
    have : (1 : ℂ) = 0 := by
      linear_combination -h1 + (P 0 0 - ((s : ℤ) : ℂ) * Complex.I * P 0 1) * e + (P 0 1 ^ 2 * Complex.I ^ 2) * hs + P 0 1 ^ 2 * Complex.I_sq
    exact one_ne_zero this
  · simp only [xOp_apply, map_sub, map_add, map_smul, hT, Fin.sum_univ_two, h2, h3]
    have h4 : Complex.I ^ 3 = -Complex.I := Complex.I_pow_three
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or d with rfl | rfl <;> match_scalars <;> push_cast <;> ring_nf <;>
      simp only [Complex.I_sq, h4] <;> ring
private theorem unit_mem (E : Fin 2 → Fin 2 → Module.End ℂ M) (Y : Submodule ℂ M) (x : M) (c : ℂ) (hx : x ∈ Y) (hW : wOp E x ∈ Y)
    (hX : ∀ s, xOp E s x ∈ Y) (hc : E 0 0 x + E 1 1 x = c • x) (i j : Fin 2) : E i j x ∈ Y := by
  have hZ : E 0 0 x + E 1 1 x ∈ Y := hc ▸ Y.smul_mem c hx
  have hH : E 0 0 x - E 1 1 x ∈ Y := by
    have := Y.smul_mem (1 / 2 : ℂ) (Y.add_mem (hX 1) (hX (-1)))
    convert this using 1
    simp only [xOp_apply]
    match_scalars <;> push_cast <;> ring
  have hS : E 0 1 x + E 1 0 x ∈ Y := by
    have := Y.sub_mem (hX 1) hH
    rw [xOp_apply, add_sub_cancel_left] at this
    exact (Y.smul_mem_iff (by simp)).1 this
  rw [wOp_apply] at hW
  refine (Y.smul_mem_iff (two_ne_zero (α := ℂ))).1 ?_
  fin_cases i <;> fin_cases j
  · convert Y.add_mem hZ hH using 1; simp [two_smul]
  · convert Y.add_mem hS hW using 1; simp [two_smul]
  · convert Y.sub_mem hS hW using 1; simp [two_smul]
  · convert Y.sub_mem hZ hH using 1; simp [two_smul]
end Units
section Forms
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
private theorem orth (a b c e : ℝ) (h1 : a * a + b * b = 1) (h2 : a * c + b * e = 0) (h3 : c * c + e * e = 1) :
    ∃ d : ℤˣ, c = -((d : ℤ) : ℝ) * b ∧ e = ((d : ℤ) : ℝ) * a := by
  have h : (a * e - b * c) * (a * e - b * c) = 1 := by
    linear_combination (c * c + e * e) * h1 + h3 - (a * c + b * e) * h2
  rcases mul_self_eq_one_iff.1 h with h | h
  · refine ⟨1, ?_, ?_⟩ <;> push_cast
    · linear_combination -c * h1 + a * h2 - b * h
    · linear_combination -e * h1 + b * h2 + a * h
  · refine ⟨-1, ?_, ?_⟩ <;> push_cast
    · linear_combination -c * h1 + a * h2 - b * h
    · linear_combination -e * h1 + b * h2 + a * h
omit [NumberField F] [IsTotallyReal F] in
private theorem row (k : TR.Kinf F 2) (v : InfinitePlace F) (i j : Fin 2) :
    k.1 i 0 v * k.1 j 0 v + k.1 i 1 v * k.1 j 1 v = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 k.2) i) j) v
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply] at h
  split_ifs at h ⊢ <;> simpa using h
private theorem nor_cpt {V : Submodule ℂ (TR.Sm F 2)} (hV : TR.IsStable V) (k : TR.Kinf F 2) (v : InfinitePlace F) (d : ℤˣ)
    (h2 : k.1 1 0 v = -((d : ℤ) : ℝ) * k.1 0 1 v) (h3 : k.1 1 1 v = ((d : ℤ) : ℝ) * k.1 0 0 v) :
    Nor V (wOp (TR.Eop v)) (xOp (TR.Eop v)) (TR.cptRep F 2 k) d := by
  refine nor_of _ V _ (hV (.cpt k)) (fun i j => ((k.1 i j v : ℝ) : ℂ)) (fun i j x => ?_) d ?_ (by exact_mod_cast h2) (by exact_mod_cast h3)
  · have h := LinearMap.congr_fun (TR.Cen.rt_Eop (Unitary.toUnits k) v i j) x
    simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply] at h
    exact h
  · have h := row k v 0 0
    rw [if_pos rfl, ← sq, ← sq] at h
    exact_mod_cast h
private theorem nor_comm {V : Submodule ℂ (TR.Sm F 2)} (v : InfinitePlace F) (T : Module.End ℂ (TR.Sm F 2)) (hV : ∀ x ∈ V, T x ∈ V)
    (h : ∀ i j x, T (TR.Eop v i j x) = TR.Eop v i j (T x)) : Nor V (wOp (TR.Eop v)) (xOp (TR.Eop v)) T 1 :=
  Nor.of_comm hV (fun x => by simp only [wOp_apply, map_sub, h]) fun s x => by simp only [xOp_apply, map_sub, map_add, map_smul, h]
private theorem eop_mem {V : Submodule ℂ (TR.Sm F 2)} (hV : TR.IsStable V) (v : InfinitePlace F) (i j : Fin 2) :
    ∀ x ∈ V, TR.Eop v i j x ∈ V := hV (.lie _)
private theorem w_mem {V : Submodule ℂ (TR.Sm F 2)} (hV : TR.IsStable V) (v : InfinitePlace F) :
    ∀ x ∈ V, wOp (TR.Eop v) x ∈ V := fun x hx => V.sub_mem (eop_mem hV v _ _ x hx) (eop_mem hV v _ _ x hx)
private theorem x_mem {V : Submodule ℂ (TR.Sm F 2)} (hV : TR.IsStable V) (v : InfinitePlace F) (s : ℤˣ) :
    ∀ x ∈ V, xOp (TR.Eop v) s x ∈ V := fun x hx =>
  V.add_mem (V.sub_mem (eop_mem hV v _ _ x hx) (eop_mem hV v _ _ x hx))
    (V.smul_mem _ (V.add_mem (eop_mem hV v _ _ x hx) (eop_mem hV v _ _ x hx)))
private theorem eop_comm {v w : InfinitePlace F} (h : v ≠ w) (i j k l : Fin 2) (x : TR.Sm F 2) :
    TR.Eop v i j (TR.Eop w k l x) = TR.Eop w k l (TR.Eop v i j x) := LinearMap.congr_fun (TR.Eop_comm h i j k l) x
private theorem gen_isStable {V : Submodule ℂ (TR.Sm F 2)} (hV : TR.IsStable V) (v : InfinitePlace F) (m : ℕ) (c : ℂ)
    (hc : HasCen V v c) : TR.IsStable (gen V (wOp (TR.Eop v)) (xOp (TR.Eop v)) m) := by
  classical
  have hr := rel_of _ (TR.glRel_Eop (a := 2) v)
  intro o
  cases o with
  | fin k => exact (nor_comm v _ (hV (.fin k)) fun i j x => (LinearMap.congr_fun (TR.lie_rt_fin _ k) x).symm).gen_mem
  | cpt k =>
    obtain ⟨d, h2, h3⟩ := orth _ _ _ _ (row k v 0 0) (row k v 0 1) (row k v 1 1)
    exact (nor_cpt hV k v d h2 h3).gen_mem
  | lie X =>
    intro x hx
    have e : X = ∑ i, ∑ j, ∑ w, X i j w • TR.toL (Matrix.single i j (Pi.single w (1 : ℝ) : TR.Rinf F)) := by
      funext a b u
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, Finset.sum_apply, Pi.single_apply]
    change TR.lie F 2 X x ∈ _
    rw [e]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun w _ => Submodule.smul_of_tower_mem _ _ ?_
    have key : TR.Eop w i j x ∈ gen V (wOp (TR.Eop v)) (xOp (TR.Eop v)) m := by
      by_cases h : w = v
      · subst h
        exact unit_mem _ _ x c hx (generated_stable_under_W hr x hx) (fun s => gen_X hr s x hx) (hc x (gen_le (x_mem hV w) hx)) i j
      · exact (nor_comm v _ (eop_mem hV w i j) (eop_comm h i j)).gen_mem x hx
    convert key using 1
    rfl
private theorem mem_ext_iff {V : Submodule ℂ (TR.Sm F 2)} (v : InfinitePlace F) (m : ℕ) (φ : TR.Sm F 2) :
    φ ∈ ext V (wOp (TR.Eop v)) (xOp (TR.Eop v)) m 1 ↔ φ ∈ V ∧ TR.Eop v 0 1 φ - TR.Eop v 1 0 φ = (Complex.I * (m + 2)) • φ ∧
      TR.Eop v 0 0 φ - TR.Eop v 1 1 φ = Complex.I • (TR.Eop v 0 1 φ + TR.Eop v 1 0 φ) := by
  refine and_congr_right fun _ => and_congr ?_ ?_
  · rw [wOp_apply]; simp
  · rw [xOp_apply, add_eq_zero_iff_eq_neg, ← neg_smul]; simp
end Forms
end UpperTheory.V.Lit.JL.DiscreteSeriesWeights
end

set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.BasicNotions MeasureTheory GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Lit UpperTheory.V.Lit.JL
open UpperTheory.V.Lit.JL.DiscreteSeriesWeights
namespace UpperTheory.V.Lit.JL
theorem _root_.solution :
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (π : DiscG F) (m : InfinitePlace F → ℕ) (c : InfinitePlace F → ℂ), (∀ v, IsDS π.V v (m v) (c v)) → ∃ φ ∈ π.V, φ ≠ 0 ∧ (∀ v, TR.Eop v 0 1 φ - TR.Eop v 1 0 φ = (Complex.I * (m v + 2)) • φ ∧ TR.Eop v 0 0 φ - TR.Eop v 1 1 φ = Complex.I • (TR.Eop v 0 1 φ + TR.Eop v 1 0 φ)) := by
  classical
  intro F _ _ _ π m c h
  let U : InfinitePlace F → ℤˣ → Submodule ℂ (TR.Sm F 2) := fun v => ext π.V (wOp (TR.Eop v)) (xOp (TR.Eop v)) (m v)
  have key : ∀ S : Finset (InfinitePlace F), ∃ φ ∈ π.V, φ ≠ 0 ∧ ∀ w ∈ S, φ ∈ U w 1 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨φ, h1, h2⟩ := Submodule.exists_mem_ne_zero_of_ne_bot π.ne_bot
      exact ⟨φ, h1, h2, by simp⟩
    | insert v S hv ih =>
      obtain ⟨φ, h1, h2, h3⟩ := ih
      obtain ⟨hc, ψ, p1, p2, p3⟩ := h v
      have hgen : gen π.V (wOp (TR.Eop v)) (xOp (TR.Eop v)) (m v) = π.V := by
        refine (π.irred _ (gen_le (x_mem π.stable v)) (gen_isStable π.stable v _ _ hc)).resolve_left fun e => p2 ?_
        have := mem_gen ((mem_ext_iff v (m v) ψ).2 ⟨p1, p3⟩) 0
        rw [e] at this
        exact this
      have hne : ∀ w ∈ S, v ≠ w := fun w hw e => hv (e ▸ hw)
      have hY : ∀ T : Module.End ℂ (TR.Sm F 2), (∀ w ∈ S, Nor π.V (wOp (TR.Eop w)) (xOp (TR.Eop w)) T 1) →
          ∀ y ∈ (⨅ w ∈ S, U w 1), T y ∈ (⨅ w ∈ S, U w 1) := fun T hT y hy => by
        simp only [Submodule.mem_iInf] at hy ⊢
        intro w hw
        have := (hT w hw).ext_mem (s := 1) (hy w hw)
        rwa [one_mul] at this
      obtain ⟨s, u, u1, u2, u3⟩ := exists_ext (rel_of _ (TR.glRel_Eop (a := 2) v)) (⨅ w ∈ S, U w 1)
        (hY _ fun w hw => nor_comm w _ (w_mem π.stable v) fun i j x => by
          simp only [wOp_apply, map_sub, eop_comm (hne w hw)])
        (fun s => hY _ fun w hw => nor_comm w _ (x_mem π.stable v s) fun i j x => by
          simp only [xOp_apply, map_sub, map_add, map_smul, eop_comm (hne w hw)])
        (hgen.ge h1) (by simpa only [Submodule.mem_iInf] using h3) h2
      refine ⟨TR.cptRep F 2 (DiscreteSeriesWeights.flip v s) u, π.stable (.cpt _) u u1.1, fun e => u3 ?_, fun w hw => ?_⟩
      · have := congrArg (TR.cptRep F 2 (DiscreteSeriesWeights.flip v s)⁻¹) e
        rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at this
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · have := (nor_cpt π.stable (DiscreteSeriesWeights.flip w s) w s (by simp [DiscreteSeriesWeights.flip]) (by simp [DiscreteSeriesWeights.flip])).ext_mem u1
          rwa [Int.units_mul_self] at this
        · have := hY _ (fun w hw => nor_cpt π.stable (DiscreteSeriesWeights.flip v s) w 1 (by simp [DiscreteSeriesWeights.flip])
            (by simp [DiscreteSeriesWeights.flip, (hne w hw).symm])) u u2
          simp only [Submodule.mem_iInf] at this
          exact this w hw
  obtain ⟨φ, h1, h2, h3⟩ := key Finset.univ
  exact ⟨φ, h1, h2, fun v => ((mem_ext_iff v (m v) φ).1 (h3 v (Finset.mem_univ v))).2⟩
end UpperTheory.V.Lit.JL
