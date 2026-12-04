-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Khead.strip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:47:10.631057+00:00
-- url     : https://prove2.me/submissions/753d4bd0-413f-46e9-a704-44437e974e85

import Definitions.hex_f4.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RegOfBound
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Definitions.hex_2b.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_EisensteinMeromorphy_DiffContOfReg
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_cd.hex_67.Thm_GlobalTheory_LFun_Bounded_differentiableOn
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_b4.hex_e7.Thm_GlobalTheory_SplitHecke_IntM_sub
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_07.hex_b9.Thm_GlobalTheory_ThK_Dbl_An_RegOn_mono
import Theorems.hex_7c.hex_5c.Thm_GlobalTheory_ThK_Dbl_An_Reg_congr
import Theorems.hex_87.hex_bf.Thm_GlobalTheory_ThK_Dbl_An_Reg_mul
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
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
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


section
noncomputable section
open Filter Topology Set GlobalTheory.Cont GlobalTheory.ThK.Dbl
namespace PositivityTheory.SiegelWeilFormula.Khead
variable {X : Type} [TopologicalSpace X] {h : X → ℝ}
private theorem regOn_mono {g : ℂ → X → ℂ} {S T : Set ℂ} (hg : An.RegOn h g S) (hT : T ⊆ S) :
    An.RegOn h g T := by
  obtain ⟨C, N, hC⟩ := hg.grow
  exact ⟨fun x => (hg.hol x).mono hT, hg.cont.mono (prod_mono hT subset_rfl),
    ⟨C, N, fun s hs x => hC s (hT hs) x⟩⟩
private theorem regOn_congr {g G : ℂ → X → ℂ} {S : Set ℂ} (hg : An.RegOn h g S)
    (he : ∀ s ∈ S, ∀ x, G s x = g s x) : An.RegOn h G S := by
  obtain ⟨C, N, hC⟩ := hg.grow
  refine ⟨fun x => (hg.hol x).congr fun s hs => he s hs x, ?_, ⟨C, N, fun s hs x => ?_⟩⟩
  · exact hg.cont.congr fun y hy => he y.1 hy.1 y.2
  · rw [he s hs x]
    exact hC s hs x
private theorem regOn_polynomial_mul_of_subset_ball {g : ℂ → X → ℂ} {S : Set ℂ} (hg : An.RegOn h g S) (c : ℂ) (R : ℝ)
    (hS : S ⊆ Metric.ball c R) (q : Polynomial ℂ) :
    An.RegOn h (fun s x => q.eval s * g s x) S := by
  obtain ⟨C, N, hC⟩ := hg.grow
  obtain ⟨M, hM⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn
    q.continuous.continuousOn
  refine ⟨fun x => q.differentiable.differentiableOn.mul (hg.hol x), ?_, ⟨max M 0 * C, N, fun s hs x => ?_⟩⟩
  · exact (q.continuous.comp continuous_fst).continuousOn.mul hg.cont
  · have h1 : ‖q.eval s‖ ≤ max M 0 :=
      (hM s (Metric.ball_subset_closedBall (hS hs))).trans (le_max_left _ _)
    rw [norm_mul, mul_assoc]
    exact mul_le_mul h1 (hC s hs x) (norm_nonneg _) (le_max_right _ _)
private theorem exists_local_regularization_of_reg_right_half {g : ℂ → X → ℂ}
    (hp : ∀ s₀ : ℂ, ∃ (k : ℕ) (H : ℂ → X → ℂ), An.Reg h H s₀ ∧ ∀ᶠ s in 𝓝[≠] s₀, ∀ x, H s x = (s - s₀) ^ k * g s x)
    {t : ℝ} (hr : ∀ s : ℂ, t < s.re → An.Reg h g s) (z : ℂ) :
    ∃ (k : ℕ) (H : ℂ → X → ℂ) (ρ : ℝ), 0 < ρ ∧ An.RegOn h H (Metric.ball z ρ) ∧
      ∀ s ∈ Metric.ball z ρ, (s ≠ z ∨ t < z.re) → ∀ x, H s x = (s - z) ^ k * g s x := by
  by_cases hz : t < z.re
  · obtain ⟨S, hS, hR⟩ := hr z hz
    obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhds_iff.mp hS
    exact ⟨0, g, ρ, hρ, regOn_mono hR hsub, fun s _ _ x => by simp⟩
  · obtain ⟨k, H, ⟨S, hS, hR⟩, hev⟩ := hp z
    obtain ⟨ρ1, hρ1, hsub⟩ := Metric.mem_nhds_iff.mp hS
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε, hE⟩ := hev
    refine ⟨k, H, min ρ1 ε, lt_min hρ1 hε,
      regOn_mono hR ((Metric.ball_subset_ball (min_le_left _ _)).trans hsub), fun s hs hne x => ?_⟩
    exact hE (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_right _ _)) (hne.resolve_right hz) x
end PositivityTheory.SiegelWeilFormula.Khead
end
end

set_option autoImplicit false
noncomputable section
open Filter Topology Set GlobalTheory.Cont GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Khead
variable {X : Type} [TopologicalSpace X] {h : X → ℝ}
namespace PositivityTheory.SiegelWeilFormula.Khead
theorem _root_.solution (h1 : ∀ x, 1 ≤ h x) {g : ℂ → X → ℂ}
    (hp : ∀ s₀ : ℂ, ∃ (k : ℕ) (H : ℂ → X → ℂ), An.Reg h H s₀ ∧ ∀ᶠ s in 𝓝[≠] s₀, ∀ x, H s x = (s - s₀) ^ k * g s x)
    {t : ℝ} (hr : ∀ s : ℂ, t < s.re → An.Reg h g s) (s₀ : ℂ) :
    ∃ (U : Set ℂ) (p : Polynomial ℂ) (G : ℂ → X → ℂ), IsOpen U ∧ IsRightDomain U ∧ s₀ ∈ U ∧ p ≠ 0 ∧
      (∀ s ∈ U, An.Reg h G s) ∧ ∀ s : ℂ, t < s.re → ∀ x, G s x = p.eval s * g s x := by
  classical
  choose k H ρ hρ hReg hEq using exists_local_regularization_of_reg_right_half hp hr
  have hKc : IsCompact ((fun r : ℝ => s₀ + (r : ℂ)) '' Icc 0 (|t - s₀.re| + 1)) :=
    isCompact_Icc.image (continuous_const.add Complex.continuous_ofReal)
  obtain ⟨F, hFK, hKF⟩ := hKc.elim_nhds_subcover (fun z => Metric.ball z (ρ z))
    (fun z _ => Metric.ball_mem_nhds z (hρ z))
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (c := fun i : F => Metric.ball (i : ℂ) (ρ i)) hKc (fun i => Metric.isOpen_ball) (by
      intro w hw
      obtain ⟨z, hzF, hwz⟩ := mem_iUnion₂.mp (hKF hw)
      exact mem_iUnion.mpr ⟨⟨z, hzF⟩, hwz⟩)
  let q : ℂ → Polynomial ℂ := fun z => ∏ z' ∈ F.erase z, (Polynomial.X - Polynomial.C z') ^ k z'
  let p : Polynomial ℂ := ∏ z' ∈ F, (Polynomial.X - Polynomial.C z') ^ k z'
  have hpq : ∀ z ∈ F, ∀ s, p.eval s = (s - z) ^ k z * (q z).eval s := by
    intro z hz s
    show Polynomial.eval s (∏ z' ∈ F, (Polynomial.X - Polynomial.C z') ^ k z') = _
    rw [← Finset.mul_prod_erase F _ hz]
    simp [q, Polynomial.eval_prod]
  have hp0 : p ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun z _ => pow_ne_zero _ (Polynomial.X_sub_C_ne_zero z)
  let G : ℂ → X → ℂ := fun s x => if s ∈ F then (q s).eval s * H s s x else p.eval s * g s x
  have hloc : ∀ z ∈ F, ∀ s ∈ Metric.ball z (ρ z), ∀ x, G s x = (q z).eval s * H z s x := by
    intro z hz s hs x
    by_cases hsF : s ∈ F
    · by_cases hsz : s = z
      · subst hsz
        simp [G, hsF]
      · have e1 : G s x = (q s).eval s * H s s x := by simp [G, hsF]
        rw [e1]
        let φ1 : ℂ → ℂ := fun w => (q s).eval w * H s w x
        let φ2 : ℂ → ℂ := fun w => (q z).eval w * H z w x
        have c1 : ContinuousAt φ1 s := (q s).continuous.continuousAt.mul
          (((hReg s).hol x s (Metric.mem_ball_self (hρ s))).differentiableAt
            (Metric.ball_mem_nhds s (hρ s))).continuousAt
        have c2 : ContinuousAt φ2 s := (q z).continuous.continuousAt.mul
          (((hReg z).hol x s hs).differentiableAt (Metric.isOpen_ball.mem_nhds hs)).continuousAt
        have hn : ∀ᶠ w in 𝓝 s, w ∈ Metric.ball s (ρ s) ∧ w ∈ Metric.ball z (ρ z) ∧ w ∈ ({z}ᶜ : Set ℂ) := by
          filter_upwards [Metric.ball_mem_nhds s (hρ s), Metric.isOpen_ball.mem_nhds hs,
            isClosed_singleton.isOpen_compl.mem_nhds hsz] with w ha hb hc
          exact ⟨ha, hb, hc⟩
        have hev : φ2 =ᶠ[𝓝[≠] s] φ1 := by
          rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
          filter_upwards [hn] with w ⟨hw1, hw2, hw3⟩ hws
          simp only [φ1, φ2]
          rw [hEq s w hw1 (Or.inl hws) x, hEq z w hw2 (Or.inl hw3) x, ← mul_assoc, ← mul_assoc,
            mul_comm ((q s).eval w), mul_comm ((q z).eval w), ← hpq s hsF w, ← hpq z hz w]
        exact tendsto_nhds_unique (c1.tendsto.mono_left nhdsWithin_le_nhds)
          ((c2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)
    · have hsz : s ≠ z := fun h' => hsF (h' ▸ hz)
      simp only [G, hsF, if_false]
      rw [hEq z s hs (Or.inl hsz) x, hpq z hz s]
      ring
  have hright : ∀ s : ℂ, t < s.re → ∀ x, G s x = p.eval s * g s x := by
    intro s hs x
    by_cases hsF : s ∈ F
    · simp only [G, hsF, if_true]
      rw [hEq s s (Metric.mem_ball_self (hρ s)) (Or.inr hs) x, hpq s hsF s]
      ring
    · simp [G, hsF]
  have hRopen : IsOpen (rightOf t) := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨(⋃ r ∈ Ici (0:ℝ), (fun w : ℂ => w - r) ⁻¹' Metric.ball s₀ (min δ 1)) ∪ rightOf t, p, G,
    ?_, ?_, ?_, hp0, ?_, hright⟩
  · exact (isOpen_biUnion fun r _ =>
      Metric.isOpen_ball.preimage (continuous_id.sub continuous_const)).union hRopen
  · refine ⟨⟨t, subset_union_right⟩, fun s hs r hr0 => ?_⟩
    rcases hs with hs | hs
    · obtain ⟨r', hr', hmem⟩ := mem_iUnion₂.mp hs
      left
      refine mem_iUnion₂.mpr ⟨r' + r, add_nonneg hr' hr0, ?_⟩
      have e : s + (r : ℂ) - ((r' + r : ℝ) : ℂ) = s - r' := by
        push_cast
        ring
      rw [mem_preimage, e]
      exact hmem
    · right
      simp only [rightOf, mem_setOf_eq] at hs ⊢
      simp only [Complex.add_re, Complex.ofReal_re]
      linarith
  · left
    refine mem_iUnion₂.mpr ⟨0, Set.mem_Ici.mpr le_rfl, ?_⟩
    simp [hδ]
  · intro s hs
    by_cases hst : t < s.re
    · obtain ⟨S, hS, hR⟩ := hr s hst
      refine ⟨S ∩ Metric.ball s 1 ∩ rightOf t,
        inter_mem (inter_mem hS (Metric.ball_mem_nhds s one_pos)) (hRopen.mem_nhds hst), ?_⟩
      exact regOn_congr (regOn_polynomial_mul_of_subset_ball (regOn_mono hR fun w hw => hw.1.1) s 1 (fun w hw => hw.1.2) p)
        fun w hw x => hright w hw.2 x
    · have hs1 := hs.resolve_right hst
      obtain ⟨r, hr0, hmem⟩ := mem_iUnion₂.mp hs1
      simp only [mem_preimage, Metric.mem_ball, dist_eq_norm] at hmem
      have hre : |(s - r - s₀).re| ≤ ‖s - r - s₀‖ := Complex.abs_re_le_norm _
      simp only [Complex.sub_re, Complex.ofReal_re] at hre
      have hst' : s.re ≤ t := not_lt.mp hst
      have hc : s₀ + (r : ℂ) ∈ (fun r : ℝ => s₀ + (r : ℂ)) '' Icc 0 (|t - s₀.re| + 1) := by
        refine ⟨r, ⟨hr0, ?_⟩, rfl⟩
        have h2 := neg_abs_le (s.re - r - s₀.re)
        have h3 := le_abs_self (t - s₀.re)
        have h4 : min δ 1 ≤ 1 := min_le_right _ _
        linarith
      obtain ⟨i, hi⟩ := hleb _ hc
      have hsb : s ∈ Metric.ball (s₀ + r) δ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have e : s - (s₀ + (r : ℂ)) = s - r - s₀ := by ring
        rw [e]
        exact lt_of_lt_of_le hmem (min_le_left _ _)
      have hsz := hi hsb
      refine ⟨Metric.ball (i : ℂ) (ρ i), Metric.isOpen_ball.mem_nhds hsz, ?_⟩
      exact regOn_congr (regOn_polynomial_mul_of_subset_ball (hReg i) i (ρ i) subset_rfl (q i)) fun w hw x => hloc i i.2 w hw x
end PositivityTheory.SiegelWeilFormula.Khead
