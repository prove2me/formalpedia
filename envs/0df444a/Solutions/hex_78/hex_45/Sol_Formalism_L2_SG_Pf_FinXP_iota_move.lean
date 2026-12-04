-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FinXP.iota_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:16:22.293561+00:00
-- url     : https://prove2.me/submissions/411d5968-c381-40aa-a7bf-b78fd632aeb9

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_03.hex_07.Thm_P2M_Formalism_L2_SG_Pf_FinXP_mem_gmap_iff__507c58134878
import Theorems.hex_13.hex_60.Thm_Formalism_L2_SG_Pf_FinXP_aut_mem
import Theorems.hex_de.hex_e7.Thm_Formalism_L2_SG_Pf_FinXP_aut_symm_mem
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_4f.hex_c5.Thm_Formalism_L2_SG_Pf_FinXP_key_mod
import Theorems.hex_06.hex_12.Thm_Formalism_L2_SG_Pf_NLam_XLam
import Theorems.hex_15.hex_3c.Thm_Formalism_L2_SG_Pf_Xsp_DC
import Theorems.hex_03.hex_64.Thm_Formalism_L2_SG_Pf_gmap_ideal_smul
import Theorems.hex_24.hex_d9.Thm_Formalism_L2_SG_Pf_gmap_toO
import Theorems.hex_82.hex_72.Thm_Formalism_L2_SG_Pf_orth_map_sat
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_69.hex_9b.Thm_Formalism_YangianSpanCharacter_P_key_mod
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_69.hex_e5.Thm_P2M_Formalism_L2_SG_Pf_gmap_inf__d4ed12e58a2b
import Theorems.hex_50.hex_bc.Thm_P2M_Formalism_L2_SG_Pf_gmap_sup__f82b2ddb6830
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_cd.hex_bf.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_nlam_inv
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_07.hex_06.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_aut_mem
import Theorems.hex_87.hex_45.Thm_PI_UnitaryGroupMassFormula_ScalRelRepFree_aut_symm_mem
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace Formalism.L2.SG.Pf.FinXP
theorem _root_.solution {Λ : Submodule (𝓞 E) S.V} {F : LFlag S r T} {G₁ G₂ K₁ K₂ : LFlag S r T'}
    {n₁ n₂ m₁ m₂ β : S.V ≃ₗ[E] S.V} (g : ℕ)
    (hn₁ : n₁ ∈ NLam Λ F) (hn₂ : n₂ ∈ NLam Λ F) (hm₁ : m₁ ∈ NLam Λ G₁) (hm₂ : m₂ ∈ NLam Λ G₂)
    (hf₁ : ∀ a, frame K₁ a = n₁ (m₁ (frame G₁ a))) (hf₂ : ∀ a, frame K₂ a = n₂ (m₂ (frame G₂ a)))
    (hβ : IsAutLam S Λ β) (hβX : (Xsp G₁).map (β : S.V →ₗ[E] S.V) = Xsp G₂)
    (h : IotaCompat Λ F G₁ G₂ β g) : IotaCompat Λ F K₁ K₂ (n₂ * m₂ * β * m₁⁻¹ * n₁⁻¹) g := by
  have hX₁ : Xsp K₁ = (Xsp G₁).map (n₁ : S.V →ₗ[E] S.V) := Xsp_DC hm₁ hf₁
  have hX₂ : Xsp K₂ = (Xsp G₂).map (n₂ : S.V →ₗ[E] S.V) := Xsp_DC hm₂ hf₂
  have hXL : ∀ {G K : LFlag S r T'} {n : S.V ≃ₗ[E] S.V}, n ∈ NLam Λ F →
      Xsp K = (Xsp G).map (n : S.V →ₗ[E] S.V) → XLam Λ K = Formalism.HermitianLatticesTheory.gmap n (XLam Λ G) := by
    intro G K n hn hX
    rw [XLam, XLam, gmap_inf', gmap_toO, hn.1.2, hX]
  have hN : ∀ {G K : LFlag S r T'} {n : S.V ≃ₗ[E] S.V}, n ∈ NLam Λ F →
      Xsp K = (Xsp G).map (n : S.V →ₗ[E] S.V) → NgX Λ g F K = Formalism.HermitianLatticesTheory.gmap n (NgX Λ g F G) := by
    intro G K n hn hX
    rw [NgX, NgX, gmap_sup', gmap_sup', gmap_ideal_smul, hn.1.2, NLam_XLam hn, hXL hn hX]
  have hLrep : ∀ {G K : LFlag S r T'} {n : S.V ≃ₗ[E] S.V}, n ∈ NLam Λ F →
      Xsp K = (Xsp G).map (n : S.V →ₗ[E] S.V) → Lrep Λ K = Formalism.HermitianLatticesTheory.gmap n (Lrep Λ G) := by
    intro G K n hn hX
    rw [Lrep, Lrep, gmap_inf', gmap_toO, hn.1.2, hX, orth_map_sat n hn.1.1]
  have hF1 : ∀ (G : LFlag S r T'), XLam Λ F ≤ NgX Λ g F G := fun G => by
    unfold NgX; exact le_sup_right.trans le_sup_left
  have hG1 : ∀ (G : LFlag S r T'), XLam Λ G ≤ NgX Λ g F G := fun G => by
    unfold NgX; exact le_sup_right
  have hshift : ∀ {n : S.V ≃ₗ[E] S.V}, n ∈ NLam Λ F → ∀ {l : S.V}, l ∈ Lrep Λ F → n.symm l - l ∈ XLam Λ F := by
    intro n hn l hl
    have hni := nlam_inv hn
    exact ⟨Λ.sub_mem (aut_symm_mem hn.1 hl.1) hl.1, hni.2.2 l hl.2⟩
  intro x' hx' l hl
  rw [hLrep hn₁ hX₁, mem_gmap_iff'] at hx'
  have hy := h _ hx' l hl
  rw [hN hn₁ hX₁, hN hn₂ hX₂, mem_gmap_iff', mem_gmap_iff', map_sub, map_sub]
  have e : n₂.symm ((n₂ * m₂ * β * m₁⁻¹ * n₁⁻¹) x') = m₂ (β (m₁.symm (n₁.symm x'))) := by
    show n₂.symm (n₂ (m₂ (β (m₁.symm (n₁.symm x'))))) = _; rw [n₂.symm_apply_apply]
  rw [e]
  have s1 := hshift hn₁ hl
  have s2 := hshift hn₂ hl
  have hk : m₂ (β (m₁.symm (n₁.symm x'))) - β (n₁.symm x') ∈ XLam Λ G₂ := by
    refine ⟨Λ.sub_mem (aut_mem hm₂.1 (aut_mem hβ (aut_symm_mem hm₁.1 hx'.1))) (aut_mem hβ hx'.1), ?_⟩
    have := key_mod hm₁ hm₂ hβ.1 hβX (τ := (1 : S.V ≃ₗ[E] S.V)) (fun x hx => hx) (fun x _ => by simp) hx'.2
    exact this
  constructor
  · intro h1
    have h2 := hy.1 (by
      have : l - n₁.symm x' = (n₁.symm l - n₁.symm x') - (n₁.symm l - l) := by abel
      rw [this]; exact sub_mem h1 (hF1 _ s1))
    have : n₂.symm l - m₂ (β (m₁.symm (n₁.symm x'))) =
        (l - β (n₁.symm x')) + (n₂.symm l - l) - (m₂ (β (m₁.symm (n₁.symm x'))) - β (n₁.symm x')) := by abel
    rw [this]; exact sub_mem (add_mem h2 (hF1 _ s2)) (hG1 _ hk)
  · intro h1
    have h2 := hy.2 (by
      have : l - β (n₁.symm x') = (n₂.symm l - m₂ (β (m₁.symm (n₁.symm x')))) - (n₂.symm l - l) +
          (m₂ (β (m₁.symm (n₁.symm x'))) - β (n₁.symm x')) := by abel
      rw [this]; exact add_mem (sub_mem h1 (hF1 _ s2)) (hG1 _ hk))
    have : n₁.symm l - n₁.symm x' = (l - n₁.symm x') + (n₁.symm l - l) := by abel
    rw [this]; exact add_mem h2 (hF1 _ s1)
end Formalism.L2.SG.Pf.FinXP
