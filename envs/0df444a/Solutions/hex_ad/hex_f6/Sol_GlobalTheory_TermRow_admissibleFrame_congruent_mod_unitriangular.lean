-- Prove2me | solution 1 for GlobalTheory.TermRow.admissibleFrame_congruent_mod_unitriangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:15.973907+00:00
-- url     : https://prove2.me/submissions/3278461d-e36f-4a32-80cd-4b5381701a64

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_48.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RatIota
import Definitions.hex_be.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticeTermAdaptedNormalForm
import Theorems.hex_5b.hex_dd.Thm_GlobalTheory_TermRow_frF_Xa
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
import Theorems.hex_90.hex_c2.Thm_Formalism_L2_SG_Pf_frameAct_split
import Theorems.hex_0a.hex_28.Thm_Formalism_L2_SG_Pf_mem_gSmul
import Theorems.hex_db.hex_90.Thm_Formalism_L2_SG_Pf_mem_of_forall_prime
import Theorems.hex_5d.hex_c8.Thm_Formalism_L2_SG_Pf_smul_O
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_97.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_le_locP__117d4f548bbf
import Theorems.hex_0b.hex_fb.Thm_P2M_PI_TCS_Tr_localization__37c301173ff3
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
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
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open NumberField Formalism.BasicNotions
open GlobalTheory GlobalTheory.TermRow
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace GlobalTheory.TermRow
theorem _root_.solution {T T' : E} (G : Formalism.MainNotions.S.Lat.LFlag S r T) (G' : Formalism.MainNotions.S.Lat.LFlag S r T') (hT : T ≠ 0)
    (hT' : T' ≠ 0) (𝔡 : Ideal (𝓞 E)) (h𝔡 : 𝔡 ≠ ⊥) (Λ : Submodule (𝓞 E) S.V) (g : ℕ) (f' : Fin r → S.V)
    (hfe' : ∀ a b, S.hT (f' a) (G'.fl.e b) = if a = b then 1 else 0)
    (hval' : ∀ c, ∀ y ∈ Λ, S.hT (f' c) y ∈ (aaI 𝔡 c : Submodule (𝓞 E) E))
    (hmem : ∀ a, ∀ x ∈ aaI 𝔡 a, x • G.fl.e a ∈ Λ) (hz : G.fl.z ∈ Λ)
    (hmem' : ∀ a, ∀ x ∈ aaI 𝔡 a, x • G'.fl.e a ∈ Λ) (hz' : G'.fl.z ∈ Λ)
    (hframe' : GlobalTheory.HermLat.IsFrame (GlobalTheory.TypeAsm.frF G'.fl hT') Λ (fun a => (aaI 𝔡 a : Submodule (𝓞 E) E)))
    (hconv' : Formalism.MainNotions.S.Lat.IsFixedConv Λ g G') (hadm : Formalism.MainNotions.S.Lat.IsAdmissible Λ g G G') :
    GlobalTheory.HermLat.IsAdm (GlobalTheory.TypeAsm.frF G.fl hT) (GlobalTheory.TypeAsm.frF G'.fl hT') Λ (g : 𝓞 E) := by
  obtain ⟨ξ, hup, hdiag, hmod⟩ := hadm

  set D := (𝔡 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) with hD
  have hD0 : D ≠ 0 := by rw [hD]; exact (FractionalIdeal.coeIdeal_ne_zero).2 h𝔡
  have hD1 : D ≤ 1 := FractionalIdeal.coeIdeal_le_one
  have hp : ∀ k : Fin r, aaI 𝔡 k = (D ^ (r - k.val))⁻¹ := by
    intro k
    rw [aaI, show -((r : ℤ) - k.val) = -((r - k.val : ℕ) : ℤ) by have := k.2; omega, zpow_neg, zpow_natCast]
  have hmono : ∀ i j : Fin r, i ≤ j → ∀ s ∈ aaI 𝔡 j, s ∈ aaI 𝔡 i := by
    intro i j hij s hs
    rw [hp] at hs ⊢
    exact FractionalIdeal.inv_anti_mono (pow_ne_zero _ hD0) (pow_ne_zero _ hD0)
      (pow_le_pow_right_of_le_one' hD1 (Nat.sub_le_sub_left (Fin.le_iff_val_le_val.1 hij) r)) hs
  have hone : ∀ i : Fin r, ∀ o : 𝓞 E, (o : E) ∈ aaI 𝔡 i := by
    intro i o
    have h1 := FractionalIdeal.inv_anti_mono (pow_ne_zero _ hD0) one_ne_zero (pow_le_one' hD1 (r - i.val))
    rw [inv_one] at h1
    rw [hp]; exact h1 ((FractionalIdeal.mem_one_iff _).2 ⟨o, rfl⟩)
  have hsmulI : ∀ i : Fin r, ∀ s ∈ aaI 𝔡 i, ∀ o : 𝓞 E, s * (o : E) ∈ aaI 𝔡 i := by
    intro i s hs o
    have := (aaI 𝔡 i : Submodule (𝓞 E) E).smul_mem o (FractionalIdeal.mem_coe.2 hs)
    rw [Algebra.smul_def, mul_comm] at this
    exact FractionalIdeal.mem_coe.1 this

  have hcs : ∀ i : Fin r, G.fl.fvec i.castSucc = G.fl.e i := GlobalTheory.TypeAsm.fv_cast G.fl
  have hls : G.fl.fvec (Fin.last r) = G.fl.z := GlobalTheory.TypeAsm.fv_last G.fl
  have h'cs : ∀ i : Fin r, G'.fl.fvec i.castSucc = G'.fl.e i := GlobalTheory.TypeAsm.fv_cast G'.fl
  have h'ls : G'.fl.fvec (Fin.last r) = G'.fl.z := GlobalTheory.TypeAsm.fv_last G'.fl
  have hXamono : ∀ m n : ℕ, m ≤ n → G.fl.Xa m ≤ G.fl.Xa n := fun m n h =>
    Submodule.span_mono (Set.image_mono fun _ hc => lt_of_lt_of_le hc h)
  have hXa'r : ∀ n : ℕ, G'.fl.Xa n ≤ G'.fl.X := fun n => Submodule.span_mono (Set.image_subset_range _ _)
  set ft := Formalism.MainNotions.S.Lat.frameAct (Formalism.MainNotions.S.Lat.frame G) ξ with hft
  have hsplit : ∀ b, ft b = (∑ i : Fin r, ((ξ i.castSucc b : 𝓞 E) : E) • G.fl.e i) +
      ((ξ (Fin.last r) b : 𝓞 E) : E) • G.fl.z := fun b => Formalism.L2.SG.Pf.frameAct_split G ξ b
  have hsplitc : ∀ b0 : Fin r, ft b0.castSucc = ∑ i : Fin r, ((ξ i.castSucc b0.castSucc : 𝓞 E) : E) • G.fl.e i := by
    intro b0
    rw [hsplit, hup _ _ (Fin.castSucc_lt_last b0), show ((0 : 𝓞 E) : E) = 0 from rfl, zero_smul, add_zero]
  have hftE : ∀ b0 : Fin r, ∀ s ∈ aaI 𝔡 b0, s • ft b0.castSucc ∈ Λ := by
    intro b0 s hs
    rw [hsplitc, Finset.smul_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_smul]
    rcases le_or_gt i b0 with h | h
    · exact hmem i _ (hsmulI i s (hmono i b0 h s hs) _)
    · rw [hup _ _ (Fin.castSucc_lt_castSucc_iff.2 h), show ((0 : 𝓞 E) : E) = 0 from rfl, mul_zero, zero_smul]
      exact Submodule.zero_mem _
  have hftZ : ∀ o : 𝓞 E, (o : E) • ft (Fin.last r) ∈ Λ := by
    intro o
    rw [hsplit, hdiag, show ((1 : 𝓞 E) : E) = 1 from rfl, one_smul, smul_add, Finset.smul_sum]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => ?_) ?_
    · rw [smul_smul]
      have h := hone i (o * ξ i.castSucc (Fin.last r))
      push_cast at h
      exact hmem i _ h
    · rw [algebraMap_smul]; exact Λ.smul_mem o hz
  have hftX : ∀ b : Fin (r + 1), ft b - G.fl.fvec b ∈ G.fl.Xa b.val := by
    intro b
    refine Fin.lastCases ?_ (fun b0 => ?_) b
    · rw [hsplit, hls, hdiag, show ((1 : 𝓞 E) : E) = 1 from rfl, one_smul, add_sub_cancel_right]
      refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, ?_, rfl⟩)
      show i.val < (Fin.last r).val
      simp
    · rw [hsplitc, hcs, ← Finset.sum_erase_add _ _ (Finset.mem_univ b0), hdiag,
        show ((1 : 𝓞 E) : E) = 1 from rfl, one_smul, add_sub_cancel_right]
      refine Submodule.sum_mem _ fun i hi => ?_
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with h | h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, by simpa using h, rfl⟩)
      · rw [hup _ _ (Fin.castSucc_lt_castSucc_iff.2 h), show ((0 : 𝓞 E) : E) = 0 from rfl, zero_smul]
        exact Submodule.zero_mem _
  have hftX1 : ∀ b0 : Fin r, ft b0.castSucc ∈ G.fl.Xa (b0.val + 1) := by
    intro b0
    have h1 := hXamono _ _ (Nat.le_succ b0.val) (hftX b0.castSucc)
    have h2 : G.fl.fvec b0.castSucc ∈ G.fl.Xa (b0.val + 1) := by
      rw [hcs]; exact Submodule.subset_span ⟨b0, by simp, rfl⟩
    have := Submodule.add_mem _ h1 h2
    rwa [sub_add_cancel] at this

  have hf'0 : ∀ (b : Fin r) (n : ℕ), n ≤ b.val → ∀ y ∈ G'.fl.Xa n, S.hT (f' b) y = 0 := by
    intro b n hn y hy
    have hle : G'.fl.Xa n ≤ LinearMap.ker (S.hT (f' b)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, hi, rfl⟩
      show S.hT (f' b) (G'.fl.e i) = 0
      rw [hfe', if_neg]
      rintro rfl
      have : b.val < n := hi
      omega
    exact hle hy
  have hcoord' : ∀ y ∈ G'.fl.X, y = ∑ b, S.hT (f' b) y • G'.fl.e b := by
    intro y hy
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 hy
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    simp [map_sum, hfe']
  have hloc : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 E), (g : 𝓞 E) ∈ P.asIdeal → ∀ y ∈ Λ, y ∈ G'.fl.X →
      ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ ∀ b, ∃ o : 𝓞 E, (o : E) = (s : E) * S.hT (f' b) y := by
    intro P hg y hy hyX
    have := P.isPrime
    obtain ⟨c, -, hc1, hl⟩ := hconv'.1 P
    have hyL : y ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Formalism.MainNotions.S.Lat.XLam Λ G') :=
      Formalism.L2.SG.Pf.le_locP' _ _ (show y ∈ Formalism.MainNotions.S.Lat.XLam Λ G' from ⟨hy, hyX⟩)
    rw [hl] at hyL
    obtain ⟨s, hs, hsy⟩ := hyL
    refine ⟨s, hs, fun b => ?_⟩
    have hspan : Submodule.span (𝓞 E) (Set.range fun a => c a • G'.fl.e a) ≤
        (1 : Submodule (𝓞 E) E).comap ((S.hT (f' b)).restrictScalars (𝓞 E)) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      show S.hT (f' b) (c a • G'.fl.e a) ∈ (1 : Submodule (𝓞 E) E)
      rw [hc1 hg a, one_smul, hfe']
      split_ifs
      · exact Submodule.mem_one.2 ⟨1, map_one _⟩
      · exact Submodule.mem_one.2 ⟨0, map_zero _⟩
    obtain ⟨o, ho⟩ := Submodule.mem_one.1 (hspan hsy)
    refine ⟨o, ?_⟩
    have e1 : (o : E) = S.hT (f' b) (s • y) := ho
    rw [e1, Formalism.L2.SG.Pf.smul_O, map_smul, smul_eq_mul]

  have hcoef : ∀ (b : Fin (r + 1)) (t : E), t ∈ GlobalTheory.HermLat.lead (GlobalTheory.TypeAsm.frF G'.fl hT') Λ b →
      t • G'.fl.fvec b ∈ Λ ∧ t • ft b ∈ Λ ∧ ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 E),
        (g : 𝓞 E) ∈ P.asIdeal → ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ ∃ o : 𝓞 E, (o : E) = (s : E) * t := by
    intro b
    refine Fin.lastCases ?_ (fun a0 => ?_) b
    · intro t hl
      rw [hframe'.2] at hl
      obtain ⟨o, rfl⟩ := Submodule.mem_one.1 hl
      refine ⟨?_, hftZ o, fun P _ => ⟨1, P.asIdeal.primeCompl.one_mem, o, by simp⟩⟩
      rw [h'ls, algebraMap_smul]; exact Λ.smul_mem o hz'
    · intro t hl
      rw [hframe'.1 a0] at hl
      have h : t ∈ aaI 𝔡 a0 := FractionalIdeal.mem_coe.1 hl
      have hm : t • G'.fl.e a0 ∈ Λ := hmem' a0 t h
      refine ⟨by rw [h'cs]; exact hm, hftE a0 t h, fun P hg => ?_⟩
      obtain ⟨s, hs, ho⟩ := hloc P hg _ hm (Submodule.smul_mem _ _ (Submodule.subset_span ⟨a0, rfl⟩))
      obtain ⟨o, ho⟩ := ho a0
      refine ⟨s, hs, o, ?_⟩
      rw [ho, map_smul, hfe', if_pos rfl, smul_eq_mul, mul_one]
  intro a t x' hx' hxa
  change x' - t • G'.fl.fvec a ∈ (GlobalTheory.TypeAsm.frF G'.fl hT').Xa a.val at hxa
  rw [frF_Xa] at hxa
  have hlead : t ∈ GlobalTheory.HermLat.lead (GlobalTheory.TypeAsm.frF G'.fl hT') Λ a := by
    show t • G'.fl.fvec a ∈ Λ ⊔ GlobalTheory.HermLat.rs (𝓞 E) ((GlobalTheory.TypeAsm.frF G'.fl hT').Xa a.val)
    rw [frF_Xa]
    have e : t • G'.fl.fvec a = x' - (x' - t • G'.fl.fvec a) := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left hx') (Submodule.mem_sup_right hxa)
  obtain ⟨hta, htft, htloc⟩ := hcoef a t hlead
  set w := x' - t • G'.fl.fvec a with hw
  have hwΛ : w ∈ Λ := Λ.sub_mem hx' hta
  have hwX : w ∈ G'.fl.X := hXa'r _ hxa
  have hc0 : ∀ b : Fin r, a.val ≤ b.val → S.hT (f' b) w = 0 := fun b hb => hf'0 b a.val hb w hxa
  have hwexp := hcoord' w hwX
  set x := t • ft a + ∑ b, S.hT (f' b) w • ft b.castSucc with hx
  have hxΛ : x ∈ Λ := Λ.add_mem htft (Submodule.sum_mem _ fun b _ =>
    hftE b _ (FractionalIdeal.mem_coe.1 (hval' b w hwΛ)))
  refine ⟨x, hxΛ, ?_, ?_⟩
  · change x - t • G.fl.fvec a ∈ (GlobalTheory.TypeAsm.frF G.fl hT).Xa a.val
    rw [frF_Xa]
    have e : x - t • G.fl.fvec a = t • (ft a - G.fl.fvec a) + ∑ b, S.hT (f' b) w • ft b.castSucc := by
      rw [hx, smul_sub]; abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.smul_mem _ t (hftX a)) (Submodule.sum_mem _ fun b _ => ?_)
    by_cases hb : a.val ≤ b.val
    · rw [hc0 b hb, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (hXamono _ _ (by omega) (hftX1 b))
  · set N : Submodule (𝓞 E) S.V := Ideal.span {(g : 𝓞 E)} • Λ with hN
    have hvΛ : x - x' ∈ Λ := Λ.sub_mem hxΛ hx'
    have hv_eq : x - x' = t • (ft a - G'.fl.fvec a) + ∑ b, S.hT (f' b) w • (ft b.castSucc - G'.fl.e b) := by
      have e1 : x' = t • G'.fl.fvec a + ∑ b, S.hT (f' b) w • G'.fl.e b := by rw [← hwexp, hw]; abel
      conv_lhs => rw [e1]
      simp only [hx, smul_sub, Finset.sum_sub_distrib]
      abel
    have hv : x - x' ∈ N := by
      apply Formalism.L2.SG.Pf.mem_of_forall_prime
      intro P
      by_cases hg : (g : 𝓞 E) ∈ P.asIdeal
      · have := P.isPrime
        obtain ⟨s0, hs0, o0, ho0⟩ := htloc P hg
        obtain ⟨s1, hs1, ho1⟩ := hloc P hg w hwΛ hwX
        choose o1 ho1 using ho1
        have hd : ∀ b, ft b - G'.fl.fvec b ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N := by
          intro b
          have h := Submodule.neg_mem _ (hmod b P hg)
          rwa [neg_sub] at h
        have hexp : (s0 * s1) • (x - x') = s1 • (o0 • (ft a - G'.fl.fvec a)) +
            s0 • ∑ b, o1 b • (ft b.castSucc - G'.fl.e b) := by
          simp only [Formalism.L2.SG.Pf.smul_O, Finset.smul_sum]
          rw [hv_eq, smul_add, Finset.smul_sum, ho0]
          congr 1
          · rw [smul_smul, smul_smul]; congr 1; push_cast; ring
          · refine Finset.sum_congr rfl fun b _ => ?_
            rw [ho1 b, smul_smul, smul_smul]; congr 1; push_cast; ring
        have hmemloc : (s0 * s1) • (x - x') ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal N := by
          rw [hexp]
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hd a)))
            (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_))
          rw [← h'cs]; exact hd b.castSucc
        obtain ⟨s2, hs2, h2⟩ := hmemloc
        exact ⟨s2 * (s0 * s1), P.asIdeal.primeCompl.mul_mem hs2 (P.asIdeal.primeCompl.mul_mem hs0 hs1),
          by rw [mul_smul]; exact h2⟩
      · exact ⟨g, hg, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) hvΛ⟩
    obtain ⟨y, hy, hgy⟩ := (Formalism.L2.SG.Pf.mem_gSmul g Λ _).1 hv
    exact ⟨y, hy, by simpa using hgy⟩
end GlobalTheory.TermRow
