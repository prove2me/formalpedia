-- Prove2me | solution 1 for GlobalTheory.EX.explicitConstants_parameterConditions_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:27:39.146547+00:00
-- url     : https://prove2.me/submissions/d05cc339-0c87-4a48-9735-43620c62c5eb

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_d5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowAndImp
import Definitions.hex_2f.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowPrimesConductorStatement
import Definitions.hex_08.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceRankKLowerUpperBounds
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RankRowsOfCrudeBounds
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogfSqLeRS
import Definitions.hex_09.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowEtaBoundsStatement
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowEtaLeWStatement
import Definitions.hex_6b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTopsBandBottomsStatement
import Definitions.hex_e2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowCloudLe
import Definitions.hex_05.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowWindowLength
import Definitions.hex_8a.hex_26.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowExact
import Definitions.hex_60.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfLeAbsNodeSubMid
import Definitions.hex_4e.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitChoiceRowWeightRatioAndLastCloudLeTwiceFStatement
import Definitions.hex_9f.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowThinSizeGe
import Definitions.hex_91.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowCloudUnitLowerStatement
import Definitions.hex_ae.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNodeGapStatement
import Definitions.hex_bd.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowGapFunFNStatement
import Definitions.hex_fd.hex_41.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowSigGaps
import Definitions.hex_9d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RbSNumeric
import Definitions.hex_20.hex_80.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowLStarStatement
import Definitions.hex_9e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowCardWordsLe
import Definitions.hex_0d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTypePrimesStatement
import Definitions.hex_69.hex_a7.Def_Development_AutomorphicArithmetic_WeightCongruences_IffNum
import Definitions.hex_6d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitConstantsParameterConditionsLarge
import Theorems.hex_82.hex_8f.Thm_GlobalTheory_EX_Std_parConsts_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f8.hex_ce.Thm_GlobalTheory_EX_SzRow_and
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_EX_SzRow_imp
import Theorems.hex_87.hex_92.Thm_GlobalTheory_EX_explicitChoice_rankK_lower_upper_bounds
import Theorems.hex_88.hex_a5.Thm_GlobalTheory_EX_szRow_card_words_le
import Theorems.hex_25.hex_7a.Thm_GlobalTheory_EX_szRow_cloud_le
import Theorems.hex_51.hex_b0.Thm_GlobalTheory_EX_szRow_exact
import Theorems.hex_1e.hex_4f.Thm_GlobalTheory_EX_szRow_logf
import Theorems.hex_36.hex_a1.Thm_GlobalTheory_EX_szRow_lowsFar
import Theorems.hex_ea.hex_fc.Thm_GlobalTheory_EX_szRow_rank_lower_bounds
import Theorems.hex_86.hex_62.Thm_GlobalTheory_EX_szRow_rbS
import Theorems.hex_f6.hex_38.Thm_GlobalTheory_EX_szRow_sig_gaps
import Theorems.hex_3b.hex_4c.Thm_GlobalTheory_EX_szRow_thinSize_ge
import Theorems.hex_e4.hex_19.Thm_GlobalTheory_EX_szRow_windowLength
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_T_explicitChoice_rowWeight_ratio_and_lastCloud_le_twice_first
import Theorems.hex_e2.hex_33.Thm_GlobalTheory_T_sizes_b_add_Sc_add_etaSz_add_div_lt_lStar
import Theorems.hex_5e.hex_5c.Thm_GlobalTheory_T_sizes_card_TT_le_Nstar_and_rhoP_le_and_bT_le
import Theorems.hex_7b.hex_86.Thm_GlobalTheory_T_sizes_del_ge_cloudUnit_and_count_bounds
import Theorems.hex_7c.hex_c4.Thm_GlobalTheory_T_sizes_etaSz_le_b_div_and_log_etaSz_le_and_t_le
import Theorems.hex_f3.hex_8a.Thm_GlobalTheory_T_sizes_exists_Y_bounds_host_g_mem_Icc_Y_two_mul_Y
import Theorems.hex_6f.hex_b5.Thm_GlobalTheory_T_sizes_host_degree_and_log_q_and_conductor_bounds
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_T_sizes_m_mul_Sc_add_etaSz_le_w_mul_L_and_bounds
import Theorems.hex_95.hex_04.Thm_GlobalTheory_T_sizes_node_bounds_le_h0
import Theorems.hex_99.hex_60.Thm_GlobalTheory_T_sizes_t_add_cube_le_h0_and_f_mul_N_pow_le_h0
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
import Theorems.hex_d1.hex_4d.Thm_UpperTheory_MUQ_num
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
namespace GlobalTheory.EX
theorem _root_.solution :
    SzRow (fun C D L => HostArith D.host → ∃ P : ParameterChoice' D L, parConsts P = C.PK ∧ P.CnW = C.P.CnW) := by
  refine SzRow.imp (
    SzRow.and GlobalTheory.T.sizes_host_degree_and_log_q_and_conductor_bounds <|
    SzRow.and GlobalTheory.EX.explicitChoice_rankK_lower_upper_bounds <|
    SzRow.and GlobalTheory.EX.szRow_rank_lower_bounds <|
    SzRow.and GlobalTheory.EX.szRow_logf <|
    SzRow.and GlobalTheory.T.sizes_etaSz_le_b_div_and_log_etaSz_le_and_t_le <|
    SzRow.and GlobalTheory.T.sizes_m_mul_Sc_add_etaSz_le_w_mul_L_and_bounds <|
    SzRow.and GlobalTheory.T.sizes_card_TT_le_Nstar_and_rhoP_le_and_bT_le <|
    SzRow.and GlobalTheory.EX.szRow_cloud_le <|
    SzRow.and GlobalTheory.EX.szRow_windowLength <|
    SzRow.and GlobalTheory.EX.szRow_exact <|
    SzRow.and GlobalTheory.EX.szRow_lowsFar <|
    SzRow.and GlobalTheory.T.explicitChoice_rowWeight_ratio_and_lastCloud_le_twice_first <|
    SzRow.and GlobalTheory.EX.szRow_thinSize_ge <|
    SzRow.and GlobalTheory.T.sizes_del_ge_cloudUnit_and_count_bounds <|
    SzRow.and GlobalTheory.T.sizes_node_bounds_le_h0 <|
    SzRow.and GlobalTheory.T.sizes_t_add_cube_le_h0_and_f_mul_N_pow_le_h0 <|
    SzRow.and GlobalTheory.EX.szRow_sig_gaps <|
    SzRow.and GlobalTheory.EX.szRow_rbS <|
    SzRow.and GlobalTheory.T.sizes_b_add_Sc_add_etaSz_add_div_lt_lStar <|
    SzRow.and GlobalTheory.EX.szRow_card_words_le <|
    GlobalTheory.T.sizes_exists_Y_bounds_host_g_mem_Icc_Y_two_mul_Y) ?_
  intro C cD ch D L hC _ h hA
  obtain ⟨⟨h_qd_pow, h_logq_ge, h_dlogL1_le, h_condE_le, h_pde_log⟩,
    ⟨h_k_low, h_k_up, h_R0_ge⟩,
    ⟨h_k_ge_m2L, h_k_ge_mx, h_klogk, h_flogk⟩,
    ⟨h_logf_le, h_log2f_le, h_loglogb, h_nW_ge⟩,
    ⟨h_eta_le, h_logeta, h_t_le_eta, h_teta, h_mteta⟩,
    ⟨h_mSeta, h_Neta, h_eta2, h_kS_le⟩,
    ⟨h_TT_card_le, h_rho_le, h_bT_le⟩,
    ⟨h_S_le, h_Del_le, h_logDel⟩,
    ⟨h_Lw_j, h_Lw_le, h_j0_le⟩,
    ⟨h_top_b1, h_cloud_le2, h_uk_extreme, h_em_win, h_nodes_gap, h_e_centred, h_e_parity, h_etaF_eq, h_pde_mod, h_pde_ne, h_ccK_log, h_ccK_le⟩,
    h_lows_far,
    ⟨h_X''_ratio, h_bm_le⟩,
    h_w''_ge,
    ⟨h_Del_ge, h_Del_count⟩,
    h_h0_ge,
    ⟨h_h0_fun, h_h0_fN⟩,
    h_sig_gaps,
    h_rbS,
    ⟨h_lstar1, h_lstar2⟩,
    h_words_le,
    h_g_Y⟩ := h
  have hp := hC.parConsts_pos
  simp only [PC.list, List.forall_mem_cons] at hp
  obtain ⟨p_CkLow, p_Ck6, p_CfL, p_cLL, p_CnW, p_Crho, p_CDelG, p_CLw, p_Cj0, p_Cw, p_cw, p_CDel, p_CCount, p_Ch0r, p_Ch0k, p_Ch0N, p_Cgap, p_CetaF, p_CY, p_CYL, p_Cpde, p_CccK, p_CF, -⟩ := hp
  exact ⟨
    { CkLow := C.P.CkLow, CkLow_pos := p_CkLow
      Ck6 := C.P.Ck6, Ck6_pos := p_Ck6
      CfL := C.P.CfL, CfL_pos := p_CfL
      cLL := C.P.cLL, cLL_pos := p_cLL
      CnW := C.P.CnW, CnW_pos := p_CnW
      Crho := C.P.Crho, Crho_pos := p_Crho
      CDelG := C.P.CDelG, CDelG_pos := p_CDelG
      CLw := C.P.CLw, CLw_pos := p_CLw
      Cj0 := C.P.Cj0, Cj0_pos := p_Cj0
      Cw := C.P.Cw, Cw_pos := p_Cw
      cw := C.P.cw, cw_pos := p_cw
      CDel := C.P.CDel, CDel_pos := p_CDel
      CCount := C.P.CCount, CCount_pos := p_CCount
      Ch0r := C.P.Ch0r, Ch0r_pos := p_Ch0r
      Ch0k := C.P.Ch0k, Ch0k_pos := p_Ch0k
      Ch0N := C.P.Ch0N, Ch0N_pos := p_Ch0N
      Cgap := C.P.Cgap, Cgap_pos := p_Cgap
      CetaF := C.P.CetaF, CetaF_pos := p_CetaF
      CY := C.P.CY, CY_pos := p_CY
      CYL := C.P.CYL, CYL_pos := p_CYL
      Cpde := C.P.Cpde, Cpde_pos := p_Cpde
      CccK := C.P.CccK, CccK_pos := p_CccK
      CF := C.P.CF, CF_pos := p_CF
      qd_pow := h_qd_pow
      logq_ge := h_logq_ge
      logDerivative_le_power := h_dlogL1_le
      condE_le := h_condE_le
      pde_log := h_pde_log
      k_low := h_k_low
      k_up := h_k_up
      radius_ge_sqrt_ratio := h_R0_ge
      k_ge_m2L := h_k_ge_m2L
      k_ge_mx := h_k_ge_mx
      klogk := h_klogk
      flogk := h_flogk
      logf_le := h_logf_le
      log_sq_conductor_le := h_log2f_le
      loglogb := h_loglogb
      nW_ge := h_nW_ge
      eta_le := h_eta_le
      logeta := h_logeta
      t_le_eta := h_t_le_eta
      teta := h_teta
      mteta := h_mteta
      mSeta := h_mSeta
      Neta := h_Neta
      eta2 := h_eta2
      kS_le := h_kS_le
      TT_card_le := h_TT_card_le
      rho_le := h_rho_le
      bT_le := h_bT_le
      S_le := h_S_le
      Del_le := h_Del_le
      logDel := h_logDel
      Lw_j := h_Lw_j
      Lw_le := h_Lw_le
      jetIndex_le_log := h_j0_le
      topPlace_first_bound := h_top_b1
      cloud_place_bound := h_cloud_le2
      uk_extreme := h_uk_extreme
      em_win := h_em_win
      nodes_gap := h_nodes_gap
      e_centred := h_e_centred
      e_mu := fun j => (h_e_parity j).num
      etaF_eq := h_etaF_eq
      pde_mod := h_pde_mod
      pde_ne := h_pde_ne
      ccK_log := h_ccK_log
      ccK_le := h_ccK_le
      lows_far := h_lows_far
      X''_ratio := h_X''_ratio
      bm_le := h_bm_le
      w''_ge := h_w''_ge
      Del_ge := h_Del_ge
      Del_count := h_Del_count
      h0_ge := h_h0_ge
      heightBound_ge_rank_cubic := h_h0_fun
      heightBound_ge_degree_power := h_h0_fN
      sig_gaps := h_sig_gaps
      rbS := h_rbS
      lstar1 := h_lstar1
      lstar2 := h_lstar2
      words_le := h_words_le
      g_Y := h_g_Y
      g_norm := hA.1
      g_mod := hA.2.1
      pde_split := hA.2.2.1
      level_split := hA.2.2.2 }, rfl, rfl⟩
end GlobalTheory.EX
