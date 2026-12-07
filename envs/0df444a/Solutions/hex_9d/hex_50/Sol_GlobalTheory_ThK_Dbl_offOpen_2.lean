-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.offOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:06:35.764021+00:00
-- url     : https://prove2.me/submissions/4874d3e9-5ee7-4fc2-ac20-7efb25e841be

import Definitions.hex_7a.hex_b4.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpenAlt
import Definitions.hex_41.hex_70.Def_Development_WeilBound_ThetaLifts_LatticeBasics_UnfoldB
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Theorems.hex_bd.hex_ef.Thm_GlobalTheory_ThK_Dbl_Off_exists_gi
import Theorems.hex_9d.hex_59.Thm_GlobalTheory_ThK_Dbl_Off_det_one
import Theorems.hex_6f.hex_0b.Thm_GlobalTheory_ThK_Dbl_Off_det_ne
import Theorems.hex_55.hex_ed.Thm_GlobalTheory_ThK_Dbl_Off_mm
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_ThK_Dbl_Off_form_mul
import Theorems.hex_6f.hex_f2.Thm_GlobalTheory_ThK_Dbl_Off_incM_zero
import Theorems.hex_7a.hex_71.Thm_GlobalTheory_ThK_Dbl_Off_Gen_fix
import Theorems.hex_e3.hex_70.Thm_GlobalTheory_ThK_Dbl_Off_Gen_cols
import Theorems.hex_22.hex_77.Thm_GlobalTheory_ThK_Dbl_Off_Gen_det
import Theorems.hex_8f.hex_20.Thm_GlobalTheory_ThK_Dbl_Off_Gen_conj
import Theorems.hex_f7.hex_20.Thm_GlobalTheory_ThK_Dbl_Off_frame
import Theorems.hex_e9.hex_3c.Thm_GlobalTheory_ThK_Dbl_Off_inj
import Theorems.hex_2a.hex_44.Thm_GlobalTheory_ThK_Dbl_Off_par_iff
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_4a.hex_2e.Thm_GlobalTheory_ThK_Dbl_IsEmb_rat
import Theorems.hex_ce.hex_91.Thm_GlobalTheory_ThK_Dbl_IsPar_inv
import Theorems.hex_6e.hex_89.Thm_GlobalTheory_ThK_Dbl_IsPar_mul
import Theorems.hex_48.hex_93.Thm_GlobalTheory_ThK_Dbl_incM_conj
import Theorems.hex_0d.hex_38.Thm_GlobalTheory_ThK_Dbl_incM_inj
import Theorems.hex_5b.hex_8f.Thm_GlobalTheory_ThK_Dbl_incM_mul
import Theorems.hex_b9.hex_0f.Thm_GlobalTheory_ThK_Dbl_mem_parabolic_GL2_iff
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_ThK_Dbl_par_rat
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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



set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Matrix PositivityTheory.ThKEnd
open Off
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution : OffOpen := by
  intro F E _ _ _ _ _ σ B₀ n Y r s _ hY e he γ hγ hno
  obtain ⟨A, B, hL, iso⟩ := frame (inv_mem hγ)
  obtain ⟨S, hS⟩ := exists_gi A
  set K := 1 - S * A with hK
  have aK : A * K = 0 := by rw [hK, Matrix.mul_sub, ← Matrix.mul_assoc, hS]; simp
  have kK : ∀ Z : Matrix (Fin n) (Fin n) E, A * Z = 0 → K * Z = Z := fun Z h => by rw [hK, Matrix.sub_mul, Matrix.mul_assoc, h]; simp
  have bC : Bᵀ * Y.J * (B * K).map σ = 0 := by
    rw [mm, ← Matrix.mul_assoc, ← iso, Matrix.mul_assoc, ← mm, aK, Matrix.map_zero _ (map_zero _), Matrix.mul_zero]
  have cC : (B * K)ᵀ * Y.J * (B * K).map σ = 0 := by
    rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, bC, Matrix.mul_zero]
  have norm : ∀ δ : UA σ Y.J, ∀ d, mat δ = incM F d → δ ∈ ratU σ Y.J → γ * e (1, δ) * γ⁻¹ ∈ par2 σ Y →
      ∃ T, d * (B * K) = B * K * T := fun δ d hd hδ hp => by
    obtain ⟨t, ht⟩ := mem_parabolic_GL2_iff.1 hp
    obtain ⟨T, hT⟩ := par_rat ht (mul_mem (mul_mem hγ ((he _ _).rat (one_mem _) hδ)) (inv_mem hγ))
    obtain ⟨a, b⟩ := (par_iff hL (he _ _)).1 ht
    rw [hT, ← incM_mul] at a
    rw [hT, hd, ← incM_mul, ← incM_mul] at b
    refine ⟨T * K, ?_⟩
    rw [Matrix.mul_assoc B, kK _ (by rw [← Matrix.mul_assoc, incM_inj a, aK]), ← Matrix.mul_assoc, ← incM_inj b, Matrix.mul_assoc]
  refine ⟨LinearMap.range (B * K).mulVecLin, fun h0 => hno ?_, ?_, fun m hm => ?_, fun δ hδ hp m hm => ?_⟩
  · have c0 : B * K = 0 := toLin'.injective (by rw [map_zero]; exact LinearMap.range_eq_bot.1 h0)
    have k0 : K = 0 := incM_inj (F := F) ((inj hL (by rw [← incM_mul, aK, incM_zero]) (by rw [← incM_mul, c0, incM_zero])).trans
      incM_zero.symm)
    obtain ⟨a, rfl⟩ : IsUnit A := (isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (sub_eq_zero.1 k0).symm)
    obtain ⟨b, rfl⟩ : IsUnit B := (isUnit_iff_isUnit_det _).2 (Ne.isUnit fun h0 => by
      have := congrArg det iso
      rw [det_mul, det_mul, det_mul, det_mul, det_transpose, det_transpose, h0, zero_mul, zero_mul,
        show (a.1.map σ).det = σ a.1.det from (RingHom.map_det σ.toRingHom _).symm] at this
      have d : a.1.det ≠ 0 := GeneralLinearGroup.det_ne_zero a
      exact mul_ne_zero (mul_ne_zero d (det_ne hY)) ((map_ne_zero σ).2 d) this)
    have ud : (b * a⁻¹).1ᵀ * Y.J * (b * a⁻¹).1.map σ = Y.J := by
      calc _ = (a⁻¹).1ᵀ * (b.1ᵀ * Y.J * b.1.map σ) * (a⁻¹).1.map σ := by
            simp only [Units.val_mul, mm, transpose_mul, Matrix.mul_assoc]
        _ = (a * a⁻¹).1ᵀ * Y.J * (a * a⁻¹).1.map σ := by
            rw [← iso]; simp only [Units.val_mul, mm, transpose_mul, Matrix.mul_assoc]
        _ = Y.J := by simp
    let δ : UA σ Y.J := ⟨GeneralLinearGroup.map (inclR (F := F) (AF F)) (b * a⁻¹), by
      show (incM F (b * a⁻¹).1)ᵀ * incM F Y.J * (incM F (b * a⁻¹).1).map (cA σ) = incM F Y.J
      rw [incM_conj, show (incM F (b * a⁻¹).1)ᵀ = incM F (b * a⁻¹).1ᵀ from rfl, ← incM_mul, ← incM_mul, ud]⟩
    refine ⟨δ⁻¹, inv_mem ⟨_, rfl⟩, inv_mem_iff.1 (mem_parabolic_GL2_iff.2 ⟨GeneralLinearGroup.map (inclR (F := F) (AF F)) a, ?_⟩)⟩
    rw [_root_.mul_inv_rev, inv_inv]
    show mat2 (e (1, δ⁻¹)) * mat2 γ⁻¹ * dC n (AE F E) = dC n (AE F E) * incM F a.1
    rw [Matrix.mul_assoc, hL, he, fromBlocks_mul_fromRows, dC, diagCols, fromRows_mul,
      show mat δ⁻¹ = incM F ((b * a⁻¹)⁻¹).1 from rfl, ← incM_mul, ← Units.val_mul, show mat (1 : UA σ Y.J) = 1 from rfl]
    simp
  · rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, form_mul, cC]; simp [form]
  · induction hm using Subgroup.closure_induction with
    | mem m hm =>
      obtain ⟨X, hX⟩ := Gen.cols hm bC
      have kk : incM F K * incM F K = incM F K := by rw [← incM_mul, kK _ aK]
      have a0 : incM F A * incM F K = 0 := by rw [← incM_mul, aK, incM_zero]
      have d1 : (1 + incM F K * X).det = 1 := det_one (Q := incM F K) (by rw [← Matrix.mul_assoc, kk]) (inj hL
        (by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a0]; simp) (by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← incM_mul, ← sub_eq_of_eq_add' hX, Matrix.sub_mul, Matrix.mul_assoc,
            ← incM_mul, Gen.fix hm, sub_self]))
      obtain ⟨t, ht⟩ := (isUnit_iff_isUnit_det _).2 (d1 ▸ isUnit_one)
      refine ⟨t, (par_iff hL (he _ _)).2 ⟨?_, ?_⟩, Units.ext (ht ▸ d1 : t.1.det = 1), Units.ext (Gen.det hm cC)⟩
      · rw [ht, Matrix.mul_add, ← Matrix.mul_assoc, a0]; simp
      · rw [ht, Matrix.mul_add, ← Matrix.mul_assoc, ← incM_mul, hX, Matrix.mul_one]
    | one => exact ⟨1, (par_iff hL (he _ _)).2 ⟨Matrix.mul_one _, (Matrix.mul_one _).trans (Matrix.one_mul _).symm⟩, map_one _, map_one _⟩
    | mul m m' _ _ h h' =>
      obtain ⟨t, a, b, c⟩ := h
      obtain ⟨t', a', b', c'⟩ := h'
      refine ⟨t * t', ?_, by rw [map_mul, b, b', mul_one], by rw [Subgroup.coe_mul, map_mul, c, c', mul_one]⟩
      convert a.mul a' using 1
      rw [show ((1, m * m') : UA σ Y.J × UA σ Y.J) = (1, m) * (1, m') by simp, map_mul]; group
    | inv m _ h =>
      obtain ⟨t, a, b, c⟩ := h
      refine ⟨t⁻¹, ?_, by rw [map_inv, b, inv_one], by rw [Subgroup.coe_inv, map_inv, c, inv_one]⟩
      convert a.inv using 1
      rw [show ((1, m⁻¹) : UA σ Y.J × UA σ Y.J) = (1, m)⁻¹ by simp, map_inv]; group
  · obtain ⟨d, hd⟩ := id hδ
    have h1 : mat δ = incM F d.1 := (congrArg Units.val hd).symm
    have h2 : mat δ⁻¹ = incM F (d⁻¹).1 := (congrArg Units.val ((map_inv _ d).trans (congrArg _ hd))).symm
    obtain ⟨T, hT⟩ := norm δ _ h1 hδ hp
    obtain ⟨T', hT'⟩ := norm δ⁻¹ _ h2 (inv_mem hδ) (by
      convert inv_mem hp using 1
      rw [show ((1, δ⁻¹) : UA σ Y.J × UA σ Y.J) = (1, δ)⁻¹ by simp, map_inv]; group)
    exact (Subgroup.closure_le ((unipU σ Y _).comap (MulAut.conj δ).toMonoidHom)).2
      (fun m hm => Subgroup.subset_closure (Gen.conj hm h1 h2 hT hT')) hm
end GlobalTheory.ThK.Dbl
