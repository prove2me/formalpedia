-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.lRed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:46:13.818672+00:00
-- url     : https://prove2.me/submissions/ff5ac7f3-4368-46b5-bbdd-d2ec7f85dbc0

import Mathlib
import Definitions.hex_13.hex_6b.Def_Development_DiscreteGroups_GlobalIrreducibility_DzMatchCut
import Definitions.hex_91.hex_d0.Def_Development_DiscreteGroups_GlobalIrreducibility_FLRight
import Definitions.hex_16.hex_11.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedInt
import Definitions.hex_37.hex_e9.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepI
import Definitions.hex_02.hex_8d.Def_Development_DiscreteGroups_GlobalIrreducibility_PhiTilde
import Theorems.hex_05.hex_38.Thm_DiscreteGroups_sglob_DzRed_phi_tilde
import Theorems.hex_38.hex_c5.Thm_DiscreteGroups_sglob_DzRed_red_tilde
import Theorems.hex_55.hex_4b.Thm_DiscreteGroups_sglob_DzRed_FL_left
import Theorems.hex_7d.hex_52.Thm_DiscreteGroups_sglob_DzRed_FL_right
import Theorems.hex_a5.hex_31.Thm_DiscreteGroups_sglob_DzRed_FL_supp
import Theorems.hex_a0.hex_0a.Thm_DiscreteGroups_sglob_DzRed_FR_left
import Theorems.hex_18.hex_cb.Thm_DiscreteGroups_sglob_DzRed_FR_right
import Theorems.hex_0a.hex_05.Thm_DiscreteGroups_sglob_DzRed_FR_supp
import Theorems.hex_b8.hex_b0.Thm_DiscreteGroups_sglob_DzRed_cellFun_eq
import Theorems.hex_60.hex_f1.Thm_DiscreteGroups_sglob_DzRed_cellFun_lower
import Theorems.hex_50.hex_2e.Thm_DiscreteGroups_sglob_DzRed_cellFun_one
import Theorems.hex_16.hex_76.Thm_DiscreteGroups_sglob_DzRed_cellFun_unip
import Theorems.hex_18.hex_30.Thm_DiscreteGroups_sglob_DzRed_exists_functional_ne
import Theorems.hex_2f.hex_2e.Thm_DiscreteGroups_sglob_DzRed_exists_lift_unipB
import Theorems.hex_31.hex_a0.Thm_DiscreteGroups_sglob_DzRed_exists_psi_ne_one
import Theorems.hex_92.hex_c5.Thm_DiscreteGroups_sglob_DzRed_integral_eq
import Theorems.hex_6d.hex_41.Thm_DiscreteGroups_sglob_DzRed_isTestFun_indicator_unipotentKOne
import Theorems.hex_8d.hex_ee.Thm_DiscreteGroups_sglob_DzRed_phi_corner
import Theorems.hex_61.hex_cf.Thm_DiscreteGroups_sglob_DzRed_red_corner
import Theorems.hex_59.hex_f9.Thm_DiscreteGroups_sglob_LConv_exists_pos_isInvIntegral
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_d9.hex_4f.Thm_GlobalTheory_GLp_Model_red_surjective
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_a6.hex_be.Thm_GlobalTheory_GLp_red_surjective
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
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
import Theorems.hex_7a.hex_89.Thm_P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
import Theorems.hex_ee.hex_6b.Thm_P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
import Theorems.hex_21.hex_6f.Thm_P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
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
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofDet___0c1eeb7f7a5b
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_ofIrrRep___6e3dac120fd0
attribute [local simp] P2M_GlobalTheory_SplitRead_Irr_toIrrRep___68d42d7a13c4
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



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial GlobalTheory.WeilDeligne GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.GLq
  GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Whittaker
open scoped Pointwise
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution : LRed := by
  intro hCG E _ _ w g _ i hi ψ₀ hψ₀ ψ hψc hψ m τ hτ σ hσ hinf τ₀ ω hω hcell e he
  obtain ⟨φ, hφ0, hφ⟩ := hinf
  have hφ' : ∀ (κ : GL (Fin (m + 1)) ℤ_[g]) (x : τ), φ (τ.ρ (GlobalTheory.GLp.red g (m + 1) κ) x) =
      σ.ρ (Matrix.GeneralLinearGroup.map i.toRingHom (GlobalTheory.GLp.inc g (m + 1) κ)) (φ x) := hφ
  have hψ' : ∀ x : ℤ_[g], ψ (i (x : ℚ_[g])) = ψ₀ (PadicInt.toZMod x) := hψ
  obtain ⟨x0, hx0⟩ := DzRed.exists_psi_ne_one i hψ' hψ₀
  have hψ1 : ψ ≠ 1 := fun h => hx0 (by rw [h, AddChar.one_apply])
  have hnt : Nontrivial σ.V := by
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hφ0 (LinearMap.ext hc)
    exact ⟨⟨φ x, 0, hx⟩⟩
  obtain ⟨L, hL0, hL⟩ := hCG (w.adicCompletion E) ψ hψc hψ1 (m + 1) σ.V σ.ρ hnt hσ
  obtain ⟨L', hL', x1, hx1⟩ := DzRed.exists_functional_ne i hi hψ' hψ₀ τ hτ σ.ρ σ.irr φ hφ' hφ0 L hL hL0
  obtain ⟨l', v', hl', hlv', hv'⟩ := hcell
  choose s hs using GlobalTheory.GLp.Model.red_surjective (g := g) m
  obtain ⟨I, hI, -, hpos⟩ := LConv.exists_pos_isInvIntegral (w.adicCompletion E) m
  refine ⟨L'.comp φ, DzRed.cellFun i τ₀.ρ l' v' s, ?_, ?_, ?_, ?_⟩
  · intro u hu x
    obtain ⟨κ, hred, hmem, hsd⟩ := DzRed.exists_lift_unipB i hi hψ' hu
    simp only [LinearMap.comp_apply]
    conv_lhs => rw [← hred]
    rw [hφ', hL' _ hmem, hsd]
  · intro h
    exact hx1 (LinearMap.congr_fun h x1)
  · refine ⟨fun u hu x => DzRed.cellFun_unip i hi hψ' τ₀.ρ l' v' hl' hv' s hs hu x,
      fun b hb x => DzRed.cellFun_lower i τ₀.ρ l' v' hv' s hs x b hb, ?_⟩
    rw [DzRed.cellFun_one i τ₀.ρ l' v' hv' s hs]
    exact hlv'
  · classical
    intro v
    have hPE : I (DzRed.FL σ.ρ τ₀.ρ L' l' (φ v) v') =
        (ω (-1) : ℂ) ^ m * e * I (DzRed.FR σ.ρ τ₀.ρ L' l' (φ v) v') :=
      he ω hω L' l' hL' hl' I hI (φ v) v'
    have intL := DzRed.integral_eq i hi I hI (DzRed.FL σ.ρ τ₀.ρ L' l' (φ v) v')
      (fun u hu x => DzRed.FL_left σ.ρ τ₀.ρ L' l' hL' hl' _ _ hu x)
      (fun x k hk => DzRed.FL_right i hi τ σ.ρ τ₀.ρ L' l' φ hφ' v' hv' v x hk)
      (fun x hx => DzRed.FL_supp i hi τ σ.ρ τ₀.ρ L' l' φ hψ' hψ₀ hτ hφ' hL' hl' v' v x hx) s hs
    have intR := DzRed.integral_eq i hi I hI (DzRed.FR σ.ρ τ₀.ρ L' l' (φ v) v')
      (fun u hu x => DzRed.FR_left σ.ρ τ₀.ρ L' l' hL' hl' _ _ hu x)
      (fun x k hk => DzRed.FR_right i hi τ σ.ρ τ₀.ρ L' l' φ hφ' v' hv' v x hk)
      (fun x hx => DzRed.FR_supp i hi τ σ.ρ τ₀.ρ L' l' φ hψ' hψ₀ hτ hφ' hL' hl' v' v x hx) s hs
    have tL : ∀ κ : Gn g m, DzRed.FL σ.ρ τ₀.ρ L' l' (φ v) v'
        (Matrix.GeneralLinearGroup.map i.toRingHom (GlobalTheory.GLp.inc g m (s κ))) =
        (L'.comp φ) (τ.ρ (tilde (corner κ)) v) * DzRed.cellFun i τ₀.ρ l' v' s (tilde κ) := by
      intro κ
      unfold DzRed.FL
      rw [← DzRed.phi_corner, ← DzRed.phi_tilde, ← hφ', ← DzRed.phi_tilde, DzRed.red_tilde, DzRed.red_corner, hs,
        ← DzRed.cellFun_eq i τ₀.ρ l' v' hv' s hs, DzRed.red_tilde, hs]
      rfl
    have tR : ∀ κ : Gn g m, DzRed.FR σ.ρ τ₀.ρ L' l' (φ v) v'
        (Matrix.GeneralLinearGroup.map i.toRingHom (GlobalTheory.GLp.inc g m (s κ))) =
        (L'.comp φ) (τ.ρ (corner κ) v) * DzRed.cellFun i τ₀.ρ l' v' s κ := by
      intro κ
      unfold DzRed.FR
      rw [← DzRed.phi_corner, ← hφ', DzRed.red_corner, hs]
      rfl
    simp only [tL, tR] at intL intR
    have hT := DzRed.isTestFun_indicator_unipotentKOne (k := w.adicCompletion E) (m := m)
    have hI1 : I (Set.indicator ((unipB (w.adicCompletion E) (Fin m) : Set _) *
        (KOne (w.adicCompletion E) (Fin m) : Set _)) 1) ≠ 0 := by
      intro h0
      have h1mem : (1 : GL (Fin m) (w.adicCompletion E)) ∈
          ((unipB (w.adicCompletion E) (Fin m) : Set (GL (Fin m) (w.adicCompletion E))) *
          (KOne (w.adicCompletion E) (Fin m) : Set (GL (Fin m) (w.adicCompletion E)))) :=
        Set.mem_mul.2 ⟨1, one_mem _, 1, one_mem _, one_mul 1⟩
      have := (hpos _ hT (fun x => by rw [Set.indicator_apply]; split_ifs <;> simp)).2 (by rw [h0]; simp) 1
      rw [Set.indicator_of_mem h1mem] at this
      simp at this
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    refine mul_left_cancel₀ hI1 ?_
    rw [← intL, hPE, mul_left_comm, intR]
    ring
end DiscreteGroups.sglob.DzType
