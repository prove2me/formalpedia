-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ApproxK.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:46.659739+00:00
-- url     : https://prove2.me/submissions/bcfdc97f-bdd1-4f5c-9344-ee568998cdc3

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_72.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_L1NormSectionBound
import Theorems.hex_fc.hex_e2.Thm_GlobalTheory_CompanionTheory_ApproxK_exists_frob_lt
import Theorems.hex_17.hex_9d.Thm_GlobalTheory_CompanionTheory_ApproxK_contDiff_bp
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_CompanionTheory_ApproxK_bp_nonneg
import Theorems.hex_2a.hex_61.Thm_GlobalTheory_CompanionTheory_ApproxK_bp_swap
import Theorems.hex_0a.hex_98.Thm_GlobalTheory_CompanionTheory_ApproxK_bp_one
import Theorems.hex_dd.hex_11.Thm_GlobalTheory_CompanionTheory_ApproxK_bp_eq_zero
import Theorems.hex_d9.hex_07.Thm_GlobalTheory_CompanionTheory_ApproxK_tsupport_bp
import Theorems.hex_b4.hex_b3.Thm_GlobalTheory_CompanionTheory_ApproxK_hasCompactSupport_bp
import Theorems.hex_9c.hex_c3.Thm_GlobalTheory_CompanionTheory_ApproxK_sec_left
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_CompanionTheory_ApproxK_l1_norm_section_bound
import Theorems.hex_44.hex_c4.Thm_GlobalTheory_CompanionTheory_ApproxK_ip_sec
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_CompanionTheory_ApproxK_peak
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_44.hex_bd.Thm_Formalism_L2_Pj_sec_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_8d.hex_6d.Thm_GlobalTheory_CompanionTheory_KerUniq_contDiff_sec
import Theorems.hex_1b.hex_a8.Thm_GlobalTheory_CompanionTheory_KerUniq_continuousOn_lg
import Theorems.hex_45.hex_6c.Thm_GlobalTheory_CompanionTheory_KerUniq_isCompact_preimage_val
import Theorems.hex_48.hex_79.Thm_GlobalTheory_CompanionTheory_KerUniq_isOpen_GLs
import Theorems.hex_2b.hex_61.Thm_GlobalTheory_CompanionTheory_KerUniq_sec_eq_zero
import Theorems.hex_a3.hex_cd.Thm_GlobalTheory_CompanionTheory_KerUniq_sec_mul
import Theorems.hex_45.hex_84.Thm_GlobalTheory_GKModule_mem_kFinVec
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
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
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.GKModule.mem_kFinVec
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
open MeasureTheory Matrix Topology Filter
open scoped ContDiff InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ApproxK
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveK
open GlobalTheory.CompanionTheory.KerUniq
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace msK
variable {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_21
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_22
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_23
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_25
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_27
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_29
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_32
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_33
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_35
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_36
attribute [local instance] GlobalTheory.CompanionTheory.ApproxK._p2m_local_instance_05d322ee2c_37
namespace GlobalTheory.CompanionTheory.ApproxK
theorem _root_.solution : LgFacts → Unimod → ApproxId := by
  intro hL _ n _ _ μ _ E
  have hLn := hL n
  have hlgK : ∀ y ∈ GLs n, ∀ k : UK n, lg (y * k.1) = lg y := by
    intro y hy k
    have := hLn.2.2.1 y hy 1 k
    simpa using this
  have hmulG : ∀ y ∈ GLs n, ∀ k : UK n, y * k.1 ∈ GLs n := by
    intro y hy k
    have hk : (k.1).det ≠ 0 := by
      have := (Matrix.isUnits_det_units (Unitary.toUnits k))
      exact this.ne_zero
    simp only [GLs, Set.mem_setOf_eq, Matrix.det_mul] at hy ⊢
    exact mul_ne_zero hy hk
  have h1G : (1 : Mat n) ∈ GLs n := by simp [GLs]

  have hnb : GLs n ∩ {y | lg y < lg (1 : Mat n) + 1} ∈ 𝓝 (1 : Mat n) := by
    have hc : ContinuousAt (lg : Mat n → ℝ) 1 := continuousOn_lg.continuousAt (isOpen_GLs.mem_nhds h1G)
    exact Filter.inter_mem (isOpen_GLs.mem_nhds h1G) (hc.eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨ε, hε, hεU⟩ := exists_frob_lt hnb
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := half_pos hε
  have hsmall : ∀ (j : ℕ) (y : Mat n), frob y ≤ δ / (j + 1) → y ∈ GLs n ∩ {y | lg y < lg (1 : Mat n) + 1} := by
    intro j y hy
    refine hεU y (lt_of_le_of_lt hy ?_)
    have hj : (1 : ℝ) ≤ j + 1 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    exact lt_of_le_of_lt (div_le_self hδ.le hj) (half_lt_self hε)
  have hsG : ∀ j, tsupport (bp δ j : Mat n → ℝ) ⊆ GLs n := fun j y hy =>
    (hsmall j y (tsupport_bp hδ j hy)).1

  set c : ℝ := (nu n).real Set.univ with hcdef
  have hcpos : 0 < c := by
    rw [hcdef, Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨isOpen_univ.measure_pos _ Set.univ_nonempty, measure_lt_top _ _⟩
  have hbc : ∀ j, Continuous fun y : G n => bp δ j y.val := fun j =>
    (contDiff_bp δ j).continuous.comp Units.continuous_val
  have hbs : ∀ j, HasCompactSupport fun y : G n => bp δ j y.val := fun j => by
    refine HasCompactSupport.intro (isCompact_preimage_val (hasCompactSupport_bp hδ j).isCompact (hsG j))
      fun y hy => ?_
    exact image_eq_zero_of_notMem_tsupport hy
  set I : ℕ → ℝ := fun j => ∫ y : G n, bp δ j y.val ∂μ with hIdef
  have hIpos : ∀ j, 0 < I j := fun j =>
    (hbc j).integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1 : G n)) (hbs j)
      (fun y => bp_nonneg δ j _) (by simp [bp_one])

  set β : ℕ → Mat n → ℝ := fun j y => (c * I j)⁻¹ * bp δ j y with hβdef
  have hβs : ∀ j, ContDiff ℝ ∞ (β j) := fun j => contDiff_const.mul (contDiff_bp δ j)
  have hβc : ∀ j, Continuous (β j) := fun j => (hβs j).continuous
  have hβ0 : ∀ j y, 0 ≤ β j y := fun j y =>
    mul_nonneg (inv_nonneg.2 (mul_pos hcpos (hIpos j)).le) (bp_nonneg δ j y)
  have hβsupp : ∀ j, tsupport (β j) ⊆ tsupport (bp δ j : Mat n → ℝ) := fun j =>
    closure_mono (Function.support_const_smul_subset ((c * I j)⁻¹) (bp δ j : Mat n → ℝ))
  have hβcs : ∀ j, HasCompactSupport (β j) := fun j =>
    IsCompact.of_isClosed_subset (hasCompactSupport_bp hδ j) (isClosed_tsupport _) (hβsupp j)
  have hβG : ∀ j, tsupport (β j) ⊆ GLs n := fun j => (hβsupp j).trans (hsG j)
  have hβint : ∀ j, ∫ y : G n, β j y.val ∂μ = c⁻¹ := by
    intro j
    simp only [hβdef]
    rw [integral_const_mul]
    have := (hIpos j).ne'
    have hc' := hcpos.ne'
    change (c * I j)⁻¹ * I j = c⁻¹
    field_simp
  have hbsw : ∀ j (k : UK n) (z : Mat n), β j (k.1 * z) = β j (z * k.1) := fun j k z => by
    simp only [hβdef, bp_swap]
  refine ⟨fun j => secL (hβc j), ?_, ?_, ?_, ?_, ?_⟩
  · intro j v
    show sec E (β j) v ∈ CE E
    exact ⟨(contDiff_sec (hβs j)).contDiffOn, fun g _ κ => sec_mul (hβc j) g κ⟩
  · refine ⟨lg (1 : Mat n) + 1, fun j v y hy hlt => ?_⟩
    show sec E (β j) v y = 0
    refine sec_eq_zero (U := GLs n ∩ {y | lg y < lg (1 : Mat n) + 1}) ?_ ?_ ?_
    · intro z hz k
      refine ⟨hmulG z hz.1 k, ?_⟩
      show lg (z * k.1) < _
      rw [hlgK z hz.1 k]
      exact hz.2
    · intro z hz
      exact hsmall j z (tsupport_bp hδ j (hβsupp j hz))
    · intro hyU
      exact absurd hyU.2 (not_lt.2 hlt.le)
  · refine ⟨1, fun j v => ?_⟩
    show l1 μ (sec E (β j) v) ≤ 1 * ‖v‖
    refine (l1_norm_section_bound μ (hβc j) (hβcs j) (hβG j) (hβ0 j) v).trans_eq ?_
    rw [hβint, mul_inv_cancel₀ hcpos.ne']
  · intro j v k y _
    exact sec_left (hbsw j) v k y
  · intro v f hf _
    have hw := peak μ (fun j y => c * β j y.val)
      (fun j => continuous_const.mul ((hβc j).comp Units.continuous_val))
      (fun j => by
        refine HasCompactSupport.mul_left (f := fun _ : G n => c) (f' := fun y : G n => β j y.val) ?_
        refine HasCompactSupport.intro (isCompact_preimage_val (hβcs j) (hβG j)) fun y hy => ?_
        exact image_eq_zero_of_notMem_tsupport hy)
      (fun j y => mul_nonneg hcpos.le (hβ0 j _))
      (fun j => by rw [integral_const_mul, hβint, mul_inv_cancel₀ hcpos.ne'])
      (by
        intro U hU
        obtain ⟨ε', hε', hU'⟩ := exists_frob_lt hU
        obtain ⟨N, hN⟩ := exists_nat_gt (δ / ε')
        filter_upwards [eventually_ge_atTop N] with j hj y hy
        have hfr : ε' ≤ frob y.val := not_lt.1 fun h => hy (hU' _ h)
        have hNj : (N : ℝ) ≤ j := by exact_mod_cast hj
        have hle : δ / ((j : ℝ) + 1) ≤ ε' := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ hε'] at hN
          nlinarith
        simp only [hβdef, bp_eq_zero hδ j (hle.trans hfr), mul_zero])
      (fun m => ⟪v, f m⟫_ℂ) (continuousOn_const.inner hf.1.continuousOn)
    refine hw.congr fun j => ?_
    show _ = ip μ (sec E (β j) v) f
    rw [ip_sec μ (hβc j) (hβcs j) (hβG j) v hf, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact mul_smul _ _ _
end GlobalTheory.CompanionTheory.ApproxK
