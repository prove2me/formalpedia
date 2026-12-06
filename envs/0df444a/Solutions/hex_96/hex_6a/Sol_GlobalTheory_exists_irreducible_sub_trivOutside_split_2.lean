-- Prove2me | solution 2 for GlobalTheory.exists_irreducible_sub_trivOutside_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:20.806271+00:00
-- url     : https://prove2.me/submissions/d98d5fe9-b21f-4f5d-a497-8f3a81049d62

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_a7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemMaxCompactOfTrivOutsideLocalIntegral
import Definitions.hex_52.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteInertHeckeSupportCosets
import Definitions.hex_d7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitaryAdmissibleMatrixCoefficient
import Definitions.hex_f4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubspaceTrivialOutsideSplitPlac
import Theorems.hex_80.hex_0c.Thm_GlobalTheory_IrrSplitSub_commute_of_trivOutside
import Theorems.hex_7c.hex_98.Thm_GlobalTheory_IrrSplitSub_cong_conj
import Theorems.hex_3f.hex_f1.Thm_GlobalTheory_IrrSplitSub_cong_factor
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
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
import Theorems.hex_b1.hex_df.Thm_Formalism_IndefR_NX_coe_sqrtO
import Theorems.hex_01.hex_07.Thm_Formalism_IndefR_NX_mulC_ofAdd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_00.hex_a9.Thm_GlobalTheory_SatInd_CosetFin_trivOutside_inv
import Theorems.hex_5e.hex_4a.Thm_GlobalTheory_SatInd_CosetFin_trivOutside_mul
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e2.hex_ea.Thm_GlobalTheory_SmoothRiesz_exists_mem_eq_on_of_finiteDimensional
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory.IrrSplitSub
namespace GlobalTheory
theorem _root_.solution : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (π : NG.FinTyp L n) (B : π.S → π.S → ℂ), (∀ x y z (c : ℂ), B x (y + c • z) = B x y + c * B x z) → (∀ x y, B x y = starRingEnd ℂ (B y x)) → (∀ x, x ≠ 0 → 0 < (B x x).re) → (∀ h (x y x' y' : π.S), (x' : GAf L n → ℂ) = NG.rt L n h x → (y' : GAf L n → ℂ) = NG.rt L n h y → B x' y' = B x y) → (∀ N : ℕ, 0 < N → FiniteDimensional ℂ ↥(Submodule.span ℂ {f | f ∈ π.S ∧ ∀ κ, NG.Cong L n N κ → NG.rt L n κ f = f})) → ∀ s : SplitPlace L, ∃ W : Submodule ℂ (GAf L n → ℂ), W ≤ π.S ∧ W ≠ ⊥ ∧ (∀ x : GAf L n, TrivOutside {s.v} x → ∀ f ∈ W, NG.rt L n x f ∈ W) ∧ ∀ W' : Submodule ℂ (GAf L n → ℂ), W' ≤ W → (∀ x : GAf L n, TrivOutside {s.v} x → ∀ f ∈ W', NG.rt L n x f ∈ W') → W' = ⊥ ∨ W' = W := by
  intro L _ _ _ n π B hlin hherm hpos hinv hadm s
  classical
  have rt_apply : ∀ (h : GAf L n) (f : GAf L n → ℂ) g, NG.rt L n h f g = f (g * h) := fun _ _ _ => rfl
  have rt_mul : ∀ (a b : GAf L n) (f : GAf L n → ℂ), NG.rt L n (a * b) f = NG.rt L n a (NG.rt L n b f) := by
    intro a b f; funext g; rw [rt_apply, rt_apply, rt_apply, mul_assoc]
  have rt_one : ∀ f : GAf L n → ℂ, NG.rt L n 1 f = f := by
    intro f; funext g; rw [rt_apply, mul_one]
  have rt_inv : ∀ (x : GAf L n) (f : GAf L n → ℂ), NG.rt L n x (NG.rt L n x⁻¹ f) = f := by
    intro x f; rw [← rt_mul, mul_inv_cancel, rt_one]
  have B0r : ∀ x, B x 0 = 0 := fun x => by simpa using hlin x 0 0 1
  have Badd : ∀ x y z, B x (y + z) = B x y + B x z := fun x y z => by simpa using hlin x y z 1
  have Bsmul : ∀ x (c : ℂ) z, B x (c • z) = c * B x z := fun x c z => by simpa [B0r] using hlin x 0 z c
  have triv_one : TrivOutside {s.v} (1 : GAf L n) := fun w _ => by
    show (1 : Matrix (Fin n) (Fin n) (AL L)).map (compAt L w) = 1
    exact Matrix.map_one _ (map_zero _) (map_one _)

  let Fix : (GAf L n → Prop) → Submodule ℂ (GAf L n → ℂ) := fun P =>
    { carrier := {f | f ∈ π.S ∧ ∀ κ, P κ → NG.rt L n κ f = f}
      add_mem' := fun {a b} ha hb => ⟨π.S.add_mem ha.1 hb.1, fun κ hκ => by rw [map_add, ha.2 κ hκ, hb.2 κ hκ]⟩
      zero_mem' := ⟨π.S.zero_mem, fun κ _ => map_zero _⟩
      smul_mem' := fun c f hf => ⟨π.S.smul_mem c hf.1, fun κ hκ => by rw [map_smul, hf.2 κ hκ]⟩ }
  have finFix : ∀ M, 0 < M → FiniteDimensional ℂ (Fix (NG.Cong L n M)) := by
    intro M hM
    have h := hadm M hM
    have e : Submodule.span ℂ {f | f ∈ π.S ∧ ∀ κ, NG.Cong L n M κ → NG.rt L n κ f = f} =
        Fix (NG.Cong L n M) := Submodule.span_eq (Fix (NG.Cong L n M))
    rw [e] at h; exact h
  obtain ⟨f₀, hf₀S, hf₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot π.ne
  obtain ⟨N, hN, hf₀N⟩ := π.smooth f₀ hf₀S
  let VN := Fix (NG.Cong L n N)
  haveI : FiniteDimensional ℂ VN := finFix N hN
  let W₀ := Fix (fun y => NG.Cong L n N y ∧ TrivOutside {s.v}ᶜ y)
  let Hst : Submodule ℂ (GAf L n → ℂ) → Prop := fun U =>
    ∀ x : GAf L n, TrivOutside {s.v} x → ∀ f ∈ U, NG.rt L n x f ∈ U
  have W₀S : W₀ ≤ π.S := fun f hf => hf.1
  have W₀st : Hst W₀ := by
    intro x hx f hf
    refine ⟨π.stable x f hf.1, fun y hy => ?_⟩
    rw [← rt_mul, ← commute_of_trivOutside s hx hy.2, rt_mul, hf.2 y hy]
  let 𝒰 : Submodule ℂ (GAf L n → ℂ) → Prop := fun U => U ≤ W₀ ∧ Hst U ∧ U ⊓ VN ≠ ⊥
  have hex : ∃ d, ∃ U, 𝒰 U ∧ Module.finrank ℂ ↥(U ⊓ VN) = d := by
    refine ⟨_, W₀, ⟨le_rfl, W₀st, ?_⟩, rfl⟩
    rw [Submodule.ne_bot_iff]
    exact ⟨f₀, ⟨⟨hf₀S, fun y hy => hf₀N y hy.1⟩, ⟨hf₀S, hf₀N⟩⟩, hf₀ne⟩
  obtain ⟨U, hU, hUd⟩ := Nat.find_spec hex
  have hmin : ∀ U', 𝒰 U' → Nat.find hex ≤ Module.finrank ℂ ↥(U' ⊓ VN) :=
    fun U' hU' => Nat.find_min' hex ⟨U', hU', rfl⟩
  let X := U ⊓ VN
  haveI : FiniteDimensional ℂ X := Submodule.finiteDimensional_of_le inf_le_right
  let gen : Set (GAf L n → ℂ) := {g | ∃ x, TrivOutside {s.v} x ∧ ∃ f ∈ X, g = NG.rt L n x f}
  let Wsp := Submodule.span ℂ gen
  have hWU : Wsp ≤ U := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, f, hf, rfl⟩; exact hU.2.1 x hx f hf.1)
  have hXW : X ≤ Wsp := fun f hf => Submodule.subset_span ⟨1, triv_one, f, hf, (rt_one f).symm⟩
  have Wst : Hst Wsp := by
    intro x hx f hf
    have : Wsp ≤ Wsp.comap (NG.rt L n x) := Submodule.span_le.2 (by
      rintro _ ⟨y, hy, g, hg, rfl⟩
      exact Submodule.subset_span ⟨x * y, GlobalTheory.SatInd.CosetFin.trivOutside_mul hx hy, g, hg, (rt_mul x y g).symm⟩)
    exact this hf
  have hWS : Wsp ≤ π.S := hWU.trans (hU.1.trans W₀S)
  refine ⟨Wsp, hWS, ?_, Wst, ?_⟩
  · intro h
    exact hU.2.2 (eq_bot_iff.2 (h ▸ hXW))
  intro W' hW'le hW'st
  by_cases hV : W' ⊓ VN = ⊥
  swap
  · right
    have h𝒰 : 𝒰 W' := ⟨hW'le.trans (hWU.trans hU.1), hW'st, hV⟩
    have hle : W' ⊓ VN ≤ X := inf_le_inf_right _ (hW'le.trans hWU)
    have heq : W' ⊓ VN = X := Submodule.eq_of_le_of_finrank_le hle (by rw [hUd]; exact hmin W' h𝒰)
    apply le_antisymm hW'le
    apply Submodule.span_le.2
    rintro _ ⟨x, hx, f, hf, rfl⟩
    have hf' : f ∈ W' ⊓ VN := heq ▸ hf
    exact hW'st x hx f hf'.1
  left
  have hW'S : W' ≤ π.S := hW'le.trans hWS

  let Bf : π.S →ₗ[ℂ] π.S →ₗ⋆[ℂ] ℂ := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun u v => B v u)
    (fun u₁ u₂ v => Badd v u₁ u₂) (fun c u v => Bsmul v c u)
    (fun u v₁ v₂ => by rw [hherm, Badd, map_add, ← hherm, ← hherm])
    (fun c u v => by rw [hherm, Bsmul, map_mul, ← hherm]; rfl)
  have hBf : ∀ u v, Bf u v = B v u := fun _ _ => rfl
  have hBfpos : ∀ v, v ≠ 0 → 0 < (Bf v v).re := fun v hv => by rw [hBf]; exact hpos v hv

  have key : ∀ w' (hw' : w' ∈ π.S), w' ∈ W' → ∀ f (hf : f ∈ π.S), f ∈ X → B ⟨w', hw'⟩ ⟨f, hf⟩ = 0 := by
    intro w' hw'S hw'W' f hfS hfX
    obtain ⟨N₁, hN₁, hw'N₁⟩ := π.smooth w' hw'S
    let F : Submodule ℂ π.S := (Fix (NG.Cong L n N₁)).comap π.S.subtype
    haveI := finFix N₁ hN₁
    haveI : FiniteDimensional ℂ F := by
      let φ : F →ₗ[ℂ] Fix (NG.Cong L n N₁) :=
        LinearMap.codRestrict (Fix (NG.Cong L n N₁)) (π.S.subtype ∘ₗ F.subtype) (fun c => c.2)
      refine Module.Finite.of_injective φ ?_
      intro a b h
      have h' := congrArg Subtype.val h
      apply Subtype.ext; apply Subtype.ext; exact h'
    let E : Submodule ℂ π.S := F ⊓ W'.comap π.S.subtype
    haveI : FiniteDimensional ℂ E := Submodule.finiteDimensional_of_le inf_le_left
    have stabE : ∀ k : GAf L n, k ∈ Umax L n → TrivOutside {s.v} k → ∀ v ∈ E,
        (⟨NG.rt L n k v, π.stable k v v.2⟩ : π.S) ∈ E := by
      intro k hkU hkT v hv
      refine ⟨⟨π.stable k v v.2, fun κ hκ => ?_⟩, hW'st k hkT v hv.2⟩
      have e : κ * k = k * (k⁻¹ * κ * k) := by group
      show NG.rt L n κ (NG.rt L n k (v : GAf L n → ℂ)) = NG.rt L n k (v : GAf L n → ℂ)
      have hfx : NG.rt L n (k⁻¹ * κ * k) (v : GAf L n → ℂ) = v := hv.1.2 _ (cong_conj hkU hκ)
      rw [← rt_mul, e, rt_mul, hfx]
    obtain ⟨u, huE, hu⟩ := GlobalTheory.SmoothRiesz.exists_mem_eq_on_of_finiteDimensional Bf hBfpos (Bf ⟨f, hfS⟩) E
    have hfixH : ∀ k, NG.Cong L n N k → TrivOutside {s.v} k → NG.rt L n k (u : GAf L n → ℂ) = u := by
      intro k hkC hkT
      let u' : π.S := ⟨NG.rt L n k u, π.stable k u u.2⟩
      have hu'E : u' ∈ E := stabE k hkC.1 hkT u huE
      have hsame : ∀ v ∈ E, Bf u' v = Bf u v := by
        intro v hv
        let v' : π.S := ⟨NG.rt L n k⁻¹ v, π.stable k⁻¹ v v.2⟩
        have hv'E : v' ∈ E := stabE k⁻¹ (Subgroup.inv_mem _ hkC.1)
          (GlobalTheory.SatInd.CosetFin.trivOutside_inv hkT) v hv
        have hkf : NG.rt L n k f = f := hfX.2.2 k hkC
        calc Bf u' v = B v u' := rfl
          _ = B v' u := hinv k v' u v u' (rt_inv k v).symm rfl
          _ = B v' ⟨f, hfS⟩ := (hu v' hv'E).symm
          _ = B v ⟨f, hfS⟩ := (hinv k v' ⟨f, hfS⟩ v ⟨f, hfS⟩ (rt_inv k v).symm hkf.symm).symm
          _ = Bf u v := hu v hv
      have hd : u' - u = 0 := by
        by_contra hne
        have h1 := hBfpos _ hne
        have h2 : Bf (u' - u) (u' - u) = 0 := by
          rw [show Bf (u' - u) = Bf u' - Bf u from map_sub Bf u' u, LinearMap.sub_apply,
            hsame _ (E.sub_mem hu'E huE), sub_self]
        rw [h2] at h1; simp at h1
      exact congrArg Subtype.val (sub_eq_zero.1 hd)
    have huW' : (u : GAf L n → ℂ) ∈ W' := huE.2
    have hfixK : ∀ κ, NG.Cong L n N κ → NG.rt L n κ (u : GAf L n → ℂ) = u := by
      intro κ hκ
      obtain ⟨x, y, hx, hxc, hy, hyc, rfl⟩ := cong_factor s N κ hκ
      have huW₀ : (u : GAf L n → ℂ) ∈ W₀ := (hW'le.trans (hWU.trans hU.1)) huW'
      rw [rt_mul, huW₀.2 y ⟨hyc, hy⟩, hfixH x hxc hx]
    have hu0 : u = 0 := by
      have hmem : (u : GAf L n → ℂ) ∈ W' ⊓ VN := ⟨huW', ⟨u.2, hfixK⟩⟩
      rw [hV, Submodule.mem_bot] at hmem
      exact Subtype.ext hmem
    have hw'E : (⟨w', hw'S⟩ : π.S) ∈ E := ⟨⟨hw'S, fun κ hκ => hw'N₁ κ hκ⟩, hw'W'⟩
    have := hu _ hw'E
    rw [hBf, hBf, hu0] at this
    rw [this]
    exact B0r _

  let Z : (w : GAf L n → ℂ) → w ∈ π.S → Submodule ℂ (GAf L n → ℂ) := fun w hw =>
    { carrier := {g | ∃ hg : g ∈ π.S, B ⟨w, hw⟩ ⟨g, hg⟩ = 0}
      add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨π.S.add_mem ha hb, by
        have := Badd ⟨w, hw⟩ ⟨a, ha⟩ ⟨b, hb⟩; rw [ha', hb', add_zero] at this; exact this⟩
      zero_mem' := ⟨π.S.zero_mem, B0r _⟩
      smul_mem' := fun c a ⟨ha, ha'⟩ => ⟨π.S.smul_mem c ha, by
        have := Bsmul ⟨w, hw⟩ c ⟨a, ha⟩; rw [ha', mul_zero] at this; exact this⟩ }
  rw [eq_bot_iff]
  intro w hw
  rw [Submodule.mem_bot]
  have hwS := hW'S hw
  have hWZ : Wsp ≤ Z w hwS := Submodule.span_le.2 (by
    rintro _ ⟨x, hx, f, hf, rfl⟩
    have hfS : f ∈ π.S := hf.2.1
    have hxw : NG.rt L n x⁻¹ w ∈ W' := hW'st x⁻¹ (GlobalTheory.SatInd.CosetFin.trivOutside_inv hx) w hw
    refine ⟨π.stable x f hfS, ?_⟩
    rw [hinv x ⟨NG.rt L n x⁻¹ w, hW'S hxw⟩ ⟨f, hfS⟩ ⟨w, hwS⟩ _ (rt_inv x w).symm rfl]
    exact key _ _ hxw f hfS hf)
  obtain ⟨_, hww⟩ := hWZ (hW'le hw)
  by_contra hne
  have := hpos ⟨w, hwS⟩ (fun h => hne (congrArg Subtype.val h))
  rw [hww] at this; simp at this
end GlobalTheory
