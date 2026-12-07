-- Prove2me | solution 2 for GlobalTheory.LocalSpan.mem_span_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:41:09.897484+00:00
-- url     : https://prove2.me/submissions/848fbc9c-d486-4c96-af9b-cdd996936dc5

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilMatrixComponentAtPlaceMemCompletedLattice
import Definitions.hex_62.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorVacuumEqSmulBasePoint
import Definitions.hex_b3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockVacuaLocalFactorsStableHeisenbergAwayStatement
import Definitions.hex_cb.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemSpanHeisenbergTranslatesOfVacuum
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_75.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddNsmulResidueAssoc
import Definitions.hex_fe.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeFinitelyGeneratedStatement
import Definitions.hex_c8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedHomLatticeMultipleMemOpenLevelStatement
import Definitions.hex_67.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocalFactorMemSpanLocalHeisenbergTranslates
import Theorems.hex_9b.hex_81.Thm_GlobalTheory_LocalSpan_idem_fin
import Theorems.hex_0d.hex_df.Thm_GlobalTheory_LocalSpan_symplO_cut
import Theorems.hex_31.hex_49.Thm_Formalism_DivisionValues_StepBAux_span_image
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_FinTranslate_heisO_heisO
import Theorems.hex_28.hex_ab.Thm_GlobalTheory_FinTranslate_symplOH_add_left
import Theorems.hex_f4.hex_4b.Thm_GlobalTheory_FinTranslate_symplOH_add_right
import Theorems.hex_04.hex_c1.Thm_GlobalTheory_FinTranslate_symplOH_skew
import Theorems.hex_bc.hex_4e.Thm_GlobalTheory_HeisVacuum_mem_span_translates_vacuum
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_69.hex_ea.Thm_GlobalTheory_LatFinMod_latO_finite_mod
import Theorems.hex_0d.hex_8d.Thm_GlobalTheory_LatticeLocal_ev_ne
import Theorems.hex_75.hex_64.Thm_GlobalTheory_LatticeLocal_ev_self
import Theorems.hex_28.hex_cd.Thm_GlobalTheory_LatticeLocal_wAt_mem_latO
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_00.hex_b3.Thm_GlobalTheory_OrientedHeis_heisO_heisO
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_c5.hex_35.Thm_GlobalTheory_OrientedHeis_symplOH_add_left
import Theorems.hex_31.hex_8f.Thm_GlobalTheory_OrientedHeis_symplOH_add_right
import Theorems.hex_a5.hex_ca.Thm_GlobalTheory_PlaceModel_half_div
import Theorems.hex_89.hex_9e.Thm_GlobalTheory_PlaceModel_isHalf_iff
import Theorems.hex_74.hex_dd.Thm_GlobalTheory_PlaceModel_latO_le_top
import Theorems.hex_ef.hex_f5.Thm_GlobalTheory_PlaceModel_mem_half
import Theorems.hex_d6.hex_25.Thm_GlobalTheory_PlaceModel_mem_of_dual
import Theorems.hex_c0.hex_f7.Thm_GlobalTheory_PlaceTensor_base_inf
import Theorems.hex_1f.hex_64.Thm_GlobalTheory_PlaceTensor_base_isLocal
import Theorems.hex_66.hex_a6.Thm_GlobalTheory_PlaceTensor_base_ne_zero
import Theorems.hex_92.hex_e6.Thm_GlobalTheory_PlaceTensor_base_std
import Theorems.hex_f5.hex_53.Thm_GlobalTheory_PlaceTensor_base_vacAt
import Theorems.hex_7b.hex_2b.Thm_GlobalTheory_PlaceTensor_latO_mono
import Theorems.hex_87.hex_71.Thm_GlobalTheory_PlaceTensor_wAt_eq_smul
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_88.hex_7e.Thm_GlobalTheory_SplitScalar_heisL_apply
import Theorems.hex_27.hex_14.Thm_GlobalTheory_SplitScalar_heisO_add_of_orth
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_cc.hex_66.Thm_GlobalTheory_SplitScalar_heisO_smul
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_0f.hex_9d.Thm_GlobalTheory_SplitScalar_latO_fin
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_SplitScalar_symplOH_add_left
import Theorems.hex_90.hex_cc.Thm_GlobalTheory_SplitScalar_symplOH_add_right
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self
import Theorems.hex_0f.hex_25.Thm_GlobalTheory_SplitScalar_symplOH_skew
import Theorems.hex_9d.hex_c1.Thm_GlobalTheory_T_completedHomLattice_finitelyGenerated
import Theorems.hex_5b.hex_5c.Thm_GlobalTheory_T_completedHomLattice_multiple_mem_open_level
import Theorems.hex_a6.hex_1a.Thm_GlobalTheory_T_fockVacua_localFactors_stable_heisenberg_away
import Theorems.hex_fc.hex_9f.Thm_GlobalTheory_T_self_dual_lattice_pairing_dual
import Theorems.hex_fd.hex_98.Thm_GlobalTheory_VacuumLine_eq_smul_base
import Theorems.hex_66.hex_26.Thm_GlobalTheory_VacuumLine_span_image
import Theorems.hex_18.hex_bf.Thm_GlobalTheory_WeilVacMove_heisO_heisO
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero
import Theorems.hex_1c.hex_32.Thm_GlobalTheory_WeilVacMove_symplOH_add_right
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_WeilVacMove_symplOH_skew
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
import Theorems.hex_68.hex_b2.Thm_P2M_ReciprocityTheory_ChartRestriction_G_FD_HermitianPairingAlgebra_smul_mem__5cba0dccb7e4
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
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


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.LocalSpan
variable {D : D7}
private theorem eq_zero_of_eq_neg_AF {F : Type} [Field F] [NumberField F] (a : AF F) (ha : a = -a) : a = 0 := by
  have h2 : (2 : F) • a = 0 := by
    calc (2 : F) • a = a + a := two_smul F a
      _ = a + -a := by rw [← ha]
      _ = 0 := by simp
  calc a = ((1 / 2 : F) * 2) • a := by norm_num
    _ = (1 / 2 : F) • ((2 : F) • a) := mul_smul _ _ _
    _ = 0 := by rw [h2, smul_zero]
private theorem isLatVac_latO_of_local_conditions {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (v : FinPl D) (f : WO S T → ℂ)
    (hoff : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun u => Sum.inl u ≠ (Sum.inl v : Place D)) f)
    (h2 : ∀ a ∈ latO S T ΛS ΛT (fun u => u = v), idem D (.inl v) • a = a → heisO ψ S T (2 • a) f = f)
    (hs : ∀ e : AE D, IsSplitIdem D e → ∀ a ∈ latO S T ΛS ΛT (fun u => u = v), idem D (.inl v) • a = a →
      IsHalf e a → heisO ψ S T a f = f)
    (P : FinPl D → Prop) : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT P) f := by
  obtain ⟨hii, hci, -⟩ := idem_fin D v
  have split : ∀ u ∈ latO S T ΛS ΛT P,
      wAt (.inl v) u ∈ latO S T ΛS ΛT (fun u => u = v) ∧
      idem D (.inl v) • wAt (.inl v) u = wAt (.inl v) u ∧
      u - wAt (.inl v) u ∈ latO S T ΛS ΛT (fun u => Sum.inl u ≠ (Sum.inl v : Place D)) ∧
      idem D (.inl v) • (u - wAt (.inl v) u) = 0 := by
    intro u hu
    obtain ⟨ha, hb, -⟩ := GlobalTheory.LatticeLocal.wAt_mem_latO D S T ΛS ΛT P u hu (.inl v)
    refine ⟨latO_mono (fun w hw => Sum.inl_injective hw.2) ha, ?_, latO_mono (fun w hw => hw.2) hb, ?_⟩
    · rw [wAt_eq_smul, smul_smul, hii]
    · rw [wAt_eq_smul, smul_sub, smul_smul, hii, sub_self]
  refine ⟨fun u hu => ?_, fun e he u hu hhu => ?_⟩
  · obtain ⟨ha, hia, hb, hib⟩ := split u hu
    have horth : symplO S T (2 • wAt (.inl v) u) (2 • (u - wAt (.inl v) u)) = 0 :=
      symplO_cut hci (by rw [smul_comm (idem D (.inl v)) (2 : ℕ), hia])
        (by rw [smul_comm (idem D (.inl v)) (2 : ℕ), hib, smul_zero])
    have hsum : 2 • u = 2 • wAt (.inl v) u + 2 • (u - wAt (.inl v) u) := by abel
    rw [hsum, GlobalTheory.SplitScalar.heisO_add_of_orth ψ S T horth, hoff.1 _ hb, h2 _ ha hia]
  · obtain ⟨ha, hia, hb, hib⟩ := split u hu
    have heu : e • u = u := (GlobalTheory.SplitScalar.isHalf_iff e u).mp hhu
    have hea : e • wAt (.inl v) u = wAt (.inl v) u := by
      rw [wAt_eq_smul, smul_smul, mul_comm, ← smul_smul, heu]
    have heb : IsHalf e (u - wAt (.inl v) u) := by
      rw [GlobalTheory.SplitScalar.isHalf_iff, smul_sub, heu, hea]
    have horth : symplO S T (wAt (.inl v) u) (u - wAt (.inl v) u) = 0 := symplO_cut hci hia hib
    have hsum : u = wAt (.inl v) u + (u - wAt (.inl v) u) := by abel
    rw [hsum, GlobalTheory.SplitScalar.heisO_add_of_orth ψ S T horth, hoff.2 e he _ hb heb,
      hs e he _ ha hia ((GlobalTheory.SplitScalar.isHalf_iff e _).mpr hea)]
end GlobalTheory.LocalSpan
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocalSpan
variable {D : D7}
set_option maxHeartbeats 1000000
namespace GlobalTheory.LocalSpan
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (sS : D.what₂.Tau → Matrix (Fin S.rank) (Fin S.rank) ℂ) (sT : D.what₂.Tau → Matrix (Fin T.rank) (Fin T.rank) ℂ) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)) (f₀ : WO S T → ℂ), IsBase ψ θ S T sS sT ΛS ΛT f₀ → ∀ (v : FinPl D) (x : WO S T → ℂ), IsLocal ψ θ S T sS sT ΛS ΛT (.inl v) x → x ∈ Submodule.span ℂ (Set.range fun w : WO S T => heisO ψ S T (wAt (.inl v) w) f₀) := by
  intro D ψ θ S T sS sT ΛS ΛT f₀ hb v x hx
  obtain ⟨hii, hci, -⟩ := idem_fin D v
  have hψ := base_std hb
  have hθ := base_inf hb
  have hsdS : IsSelfDualC S ΛS := hb.2.2.1
  have hsdT : IsSelfDualC T ΛT := hb.2.2.2.1
  have hloc0 : IsLocal ψ θ S T sS sT ΛS ΛT (.inl v) f₀ := base_isLocal hb (.inl v)
  have hvac0 : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun u => u = v) f₀ := base_vacAt hb (.inl v)
  have hglob := GlobalTheory.T.self_dual_lattice_pairing_dual D ψ S T ΛS ΛT hψ hsdS hsdT
  have hcl : ∀ f, IsLocal ψ θ S T sS sT ΛS ΛT (.inl v) f →
      (∀ w : WO S T, IsLocal ψ θ S T sS sT ΛS ΛT (.inl v) (heisO ψ S T (wAt (.inl v) w) f)) ∧
      (∀ (c : ℂ) g, IsLocal ψ θ S T sS sT ΛS ΛT (.inl v) g →
        IsLocal ψ θ S T sS sT ΛS ΛT (.inl v) (c • f + g)) := fun f hf =>
    ⟨((GlobalTheory.T.fockVacua_localFactors_stable_heisenberg_away D ψ θ S T sS sT ΛS ΛT hψ hθ f hf.1).2 (.inl v) hf).1,
      ((GlobalTheory.T.fockVacua_localFactors_stable_heisenberg_away D ψ θ S T sS sT ΛS ΛT hψ hθ f hf.1).2 (.inl v) hf).2.1⟩
  have h0loc : IsLocal ψ θ S T sS sT ΛS ΛT (.inl v) 0 := by
    have h := (hcl f₀ hloc0).2 (-1) f₀ hloc0
    simpa using h
  have hvAll0 : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) f₀ :=
    isLatVac_latO_of_local_conditions v f₀ hloc0.2.1 (fun a ha _ => hvac0.1 a ha) (fun e he a ha _ hh => hvac0.2 e he a ha hh) _
  let Msub : Submodule ℂ (WO S T → ℂ) :=
    { carrier := {f | IsLocal ψ θ S T sS sT ΛS ΛT (.inl v) f}
      add_mem' := fun {f g} hf hg => by
        have h := (hcl f hf).2 1 g hg
        simpa using h
      zero_mem' := h0loc
      smul_mem' := fun c f hf => by
        have h := (hcl f hf).2 c 0 h0loc
        simpa using h }
  let X := cutPts S T (idem D (.inl v))
  let ρ : ↥X → ↥Msub →ₗ[ℂ] ↥Msub := fun y =>
    { toFun := fun m => ⟨heisO ψ S T (y : WO S T) m, by
        have hy : idem D (.inl v) • (y : WO S T) = y := y.2
        have h := (hcl m m.2).1 y
        rwa [wAt_eq_smul, hy] at h⟩
      map_add' := fun m m' => Subtype.ext (by
        show heisO ψ S T (y : WO S T) ((m : WO S T → ℂ) + m') = heisO ψ S T y m + heisO ψ S T y m'
        rw [← GlobalTheory.SplitScalar.heisL_apply, map_add, GlobalTheory.SplitScalar.heisL_apply, GlobalTheory.SplitScalar.heisL_apply])
      map_smul' := fun c m => Subtype.ext (by
        show heisO ψ S T (y : WO S T) (c • (m : WO S T → ℂ)) = c • heisO ψ S T y m
        exact GlobalTheory.SplitScalar.heisO_smul ψ S T y c m) }
  let e0 : ↥Msub := ⟨f₀, hloc0⟩
  let β : ↥X → ↥X → ℂ := fun y z => ψ (symplOH S T y z)
  let Λ : AddSubgroup ↥X := (latO S T ΛS ΛT fun u => u = v).comap X.subtype
  have hl : ∀ a b c : ↥X, β (a + b) c = β a c * β b c := fun a b c => by
    show ψ (symplOH S T ((a + b : ↥X) : WO S T) c) = ψ (symplOH S T a c) * ψ (symplOH S T b c)
    rw [AddSubgroup.coe_add, GlobalTheory.SplitScalar.symplOH_add_left, AddChar.map_add_eq_mul]
  have hr : ∀ a b c : ↥X, β a (b + c) = β a b * β a c := fun a b c => by
    show ψ (symplOH S T a ((b + c : ↥X) : WO S T)) = ψ (symplOH S T a b) * ψ (symplOH S T a c)
    rw [AddSubgroup.coe_add, GlobalTheory.SplitScalar.symplOH_add_right, AddChar.map_add_eq_mul]
  have hd : ∀ a : ↥X, β a a = 1 := fun a => by
    show ψ (symplOH S T a a) = 1
    rw [eq_zero_of_eq_neg_AF _ (GlobalTheory.SplitScalar.symplOH_skew S T a a), AddChar.map_zero_eq_one]
  have h0 : ∀ m : ↥Msub, ρ 0 m = m := fun m => Subtype.ext (by
    show heisO ψ S T ((0 : ↥X) : WO S T) m = m
    rw [AddSubgroup.coe_zero, GlobalTheory.SplitScalar.heisO_zero])
  have hρ : ∀ (a b : ↥X) (m : ↥Msub), ρ a (ρ b m) = β a b • ρ (a + b) m := fun a b m => Subtype.ext (by
    show heisO ψ S T a (heisO ψ S T b m) = ψ (symplOH S T a b) • heisO ψ S T ((a + b : ↥X) : WO S T) m
    rw [AddSubgroup.coe_add]
    exact GlobalTheory.SplitScalar.heisO_heisO ψ S T a b m)
  have hsq : ∀ y z : ↥X, β y z ^ 2 = ψ (symplO S T y z) := fun y z => by
    show ψ (symplOH S T y z) ^ 2 = _
    rw [sq, ← AddChar.map_add_eq_mul, GlobalTheory.SplitScalar.symplOH_add_self]
  have hΛ : ∀ y : ↥X, y ∈ Λ ↔ ∀ a ∈ Λ, β y a ^ 2 = 1 := by
    intro y
    constructor
    · intro hy a ha
      have hy' : (y : WO S T) ∈ latO S T ΛS ΛT (fun u => u = v) := hy
      have ha' : (a : WO S T) ∈ latO S T ΛS ΛT (fun u => u = v) := ha
      rw [hsq]
      have hyall := GlobalTheory.PlaceModel.latO_le_top _ hy'
      exact ((hglob.1 _ (GlobalTheory.SplitScalar.latO_fin hyall)).mp hyall) _ (GlobalTheory.PlaceModel.latO_le_top _ ha')
    · intro h
      have hε0 : IsPlaceIdem D v (pairA D.host.F 0 (singleV D.host.F v 1)) :=
        ⟨singleV D.host.F v 1, rfl, GlobalTheory.LatticeLocal.ev_self D.host.F v,
          fun w hw => GlobalTheory.LatticeLocal.ev_ne D.host.F hw⟩
      have hm := GlobalTheory.PlaceModel.mem_of_dual (ψ := ψ) hε0 hglob.1 (a := idem D (.inl v)) hii hii
        (by rw [hci]; exact hii) (y : WO S T) ((GlobalTheory.PlaceModel.mem_half S T).mpr y.2)
        (fun z hz => by
          have hz2 : idem D (.inl v) • z = z := by
            have h3 := (GlobalTheory.PlaceModel.mem_half S T).mp (AddSubgroup.mem_inf.mp hz).2
            rwa [hci] at h3
          have h4 := h ⟨z, hz2⟩ (AddSubgroup.mem_inf.mp hz).1
          rwa [hsq] at h4)
      exact (AddSubgroup.mem_inf.mp hm).1
  have hdiv : ∀ N : ℕ, 0 < N → ∀ y : ↥X, ∃ z : ↥X, N • z = y := fun N hN y => by
    obtain ⟨z, hz, hzN⟩ := GlobalTheory.PlaceModel.half_div S T (idem D (.inl v)) N hN (y : WO S T)
      ((GlobalTheory.PlaceModel.mem_half S T).mpr y.2)
    exact ⟨⟨z, (GlobalTheory.PlaceModel.mem_half S T).mp hz⟩, Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact hzN)⟩
  have hFGS : ΛS.FG := hsdS.1.fg
  have hFGT : ΛT.FG := hsdT.1.fg
  have hfin : ∀ N : ℕ, 0 < N → ∃ R : Set ↥X, R.Finite ∧ ∀ t ∈ Λ, ∃ r ∈ R, ∃ u ∈ Λ, t = r + N • u := by
    intro N hN
    obtain ⟨R0, hR0, hR0m⟩ := GlobalTheory.LatFinMod.latO_finite_mod D S T ΛS ΛT hFGS hFGT (fun u => u = v) N hN
    have hcut : ∀ w : WO S T, idem D (.inl v) • (idem D (.inl v) • w) = idem D (.inl v) • w := fun w => by
      rw [smul_smul, hii]
    refine ⟨(fun r => (⟨idem D (.inl v) • r, hcut r⟩ : ↥X)) '' R0, hR0.image _, ?_⟩
    intro t ht
    obtain ⟨r, hr, u, hu, htu⟩ := hR0m (t : WO S T) ht
    have hu' : idem D (.inl v) • u ∈ latO S T ΛS ΛT (fun w => w = v) := by
      rw [← wAt_eq_smul]
      exact latO_mono (fun w hw => Sum.inl_injective hw.2)
        (GlobalTheory.LatticeLocal.wAt_mem_latO D S T ΛS ΛT (fun w => w = v) u hu (.inl v)).1
    refine ⟨⟨idem D (.inl v) • r, hcut r⟩, ⟨r, hr, rfl⟩, ⟨idem D (.inl v) • u, hcut u⟩, hu', ?_⟩
    apply Subtype.ext
    rw [AddSubgroup.coe_add, AddSubgroup.coe_nsmul]
    show (t : WO S T) = idem D (.inl v) • r + N • (idem D (.inl v) • u)
    have ht2 : idem D (.inl v) • (t : WO S T) = t := t.2
    rw [← ht2, htu, smul_add, smul_comm (idem D (.inl v)) N u]
  have he : e0 ≠ 0 := fun h => base_ne_zero hb (congrArg Subtype.val h)
  have hε : ∀ u ∈ Λ, ∃ ε : ℂ, ρ u e0 = ε • e0 := fun u hu => by
    have hu' : (u : WO S T) ∈ latO S T ΛS ΛT (fun w => w = v) := hu
    obtain ⟨ε, -, hε⟩ := hglob.2.2 f₀ hvAll0 u (GlobalTheory.PlaceModel.latO_le_top _ hu')
    exact ⟨ε, Subtype.ext (hε f₀ hvAll0)⟩
  have h2 : ∀ u ∈ Λ, ρ (2 • u) e0 = e0 := fun u hu => Subtype.ext (by
    show heisO ψ S T ((2 • u : ↥X) : WO S T) f₀ = f₀
    rw [AddSubgroup.coe_nsmul]
    exact hvac0.1 _ hu)
  have hvac : ∀ m : ↥Msub, (∀ u ∈ Λ, ∀ ε : ℂ, ρ u e0 = ε • e0 → ρ u m = ε • m) → ∃ c : ℂ, m = c • e0 := by
    intro m hm
    have hmloc : IsLocal ψ θ S T sS sT ΛS ΛT (.inl v) m := m.2
    have hmAll : IsLatVac (heisO ψ S T) (latO S T ΛS ΛT fun _ => True) m := by
      refine isLatVac_latO_of_local_conditions (ψ := ψ) (S := S) (T := T) (ΛS := ΛS) (ΛT := ΛT) v (m : WO S T → ℂ) hmloc.2.1 (fun a ha hia => ?_) (fun e he a ha hia hh => ?_) _
      · have h2a : idem D (.inl v) • (2 • a) = 2 • a := by
          rw [smul_comm (idem D (.inl v)) (2 : ℕ), hia]
        have h3 := hm ⟨2 • a, h2a⟩ (nsmul_mem ha 2) 1 (Subtype.ext (by
          show heisO ψ S T (2 • a) f₀ = (1 : ℂ) • f₀
          rw [one_smul]
          exact hvac0.1 a ha))
        have h4 : heisO ψ S T (2 • a) m = (1 : ℂ) • (m : WO S T → ℂ) := congrArg Subtype.val h3
        rwa [one_smul] at h4
      · have h3 := hm ⟨a, hia⟩ ha 1 (Subtype.ext (by
          show heisO ψ S T a f₀ = (1 : ℂ) • f₀
          rw [one_smul]
          exact hvac0.2 e he a ha hh))
        have h4 : heisO ψ S T a m = (1 : ℂ) • (m : WO S T → ℂ) := congrArg Subtype.val h3
        rwa [one_smul] at h4
    obtain ⟨c, hc⟩ := GlobalTheory.VacuumLine.eq_smul_base D ψ θ S T sS sT ΛS ΛT f₀ hb m hmloc.1 hmAll
      (fun τ => hmloc.2.2 τ Sum.inr_ne_inl)
    exact ⟨c, Subtype.ext hc⟩
  have hv : ∃ N : ℕ, 0 < N ∧ ∀ u ∈ Λ, ρ (N • u) ⟨x, hx⟩ = ⟨x, hx⟩ := by
    obtain ⟨U, hUo, hU⟩ := hx.1.level
    obtain ⟨N, hN, hNU⟩ :=
      (GlobalTheory.T.completedHomLattice_multiple_mem_open_level D S T ΛS ΛT hsdS hsdT (GlobalTheory.T.completedHomLattice_finitelyGenerated D S T ΛS ΛT hsdS hsdT)).1 U hUo
    refine ⟨N, hN, fun u hu => Subtype.ext ?_⟩
    have hu' : (u : WO S T) ∈ latO S T ΛS ΛT (fun w => w = v) := hu
    have hall := GlobalTheory.PlaceModel.latO_le_top _ hu'
    show heisO ψ S T ((N • u : ↥X) : WO S T) x = x
    rw [AddSubgroup.coe_nsmul]
    exact hU _ (hNU _ hall) (GlobalTheory.SplitScalar.latO_fin (nsmul_mem hall N))
  have hmem := GlobalTheory.HeisVacuum.mem_span_translates_vacuum ↥X ↥Msub β ρ Λ e0 hl hr hd h0 hρ hΛ hdiv hfin he
    hε h2 hvac ⟨x, hx⟩ hv
  have hmap := Submodule.mem_map_of_mem (f := Msub.subtype) hmem
  rw [← Submodule.span_image] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
  refine ⟨(y : WO S T), ?_⟩
  have hy : idem D (.inl v) • (y : WO S T) = y := y.2
  show heisO ψ S T (wAt (.inl v) (y : WO S T)) f₀ = heisO ψ S T (y : WO S T) f₀
  rw [wAt_eq_smul, hy]
end GlobalTheory.LocalSpan
