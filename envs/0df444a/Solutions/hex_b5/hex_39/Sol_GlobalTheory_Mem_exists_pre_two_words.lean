-- Prove2me | solution 1 for GlobalTheory.Mem.exists_pre_two_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:27:55.971913+00:00
-- url     : https://prove2.me/submissions/b82be71b-ef16-449d-abd9-90c9a6103491

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_b2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHostCongruencePrimesStatement
import Definitions.hex_22.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelCharactersLargeStatement
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesOfCh
import Definitions.hex_13.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraWeightsStatement
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatBoundPre
import Theorems.hex_a3.hex_14.Thm_GlobalTheory_Mem_exists_nat_bound_pre
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_fc.Thm_Formalism_HC_cyclicFrame_index
import Theorems.hex_7e.hex_72.Thm_Formalism_HC_frameCyc_h_injective
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ba.hex_5c.Thm_GlobalTheory_HostSplit_ncard_placesOver
import Theorems.hex_b7.hex_7d.Thm_GlobalTheory_HostSplit_split_of_one_mod
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
import Theorems.hex_00.hex_44.Thm_GlobalTheory_Mem_exists_diagSpaces_ofCh
import Theorems.hex_1b.hex_c3.Thm_GlobalTheory_T_exists_harish_chandra_weights
import Theorems.hex_4f.hex_a3.Thm_GlobalTheory_T_exists_host_congruence_primes
import Theorems.hex_4a.hex_91.Thm_GlobalTheory_T_exists_level_characters_large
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
import Theorems.hex_51.hex_52.Thm_UpperTheory_Mu_muq_of_const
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem
namespace GlobalTheory.Mem
theorem _root_.solution : ∃ B : Pre, Nonempty (PreX B) ∧ 2 ≤ Fintype.card B.Word ∧ B.host.TT.Nonempty ∧ (letI := B.host.cmStar; DiagSpaces B.sp ∧ ∀ j, B.sp.Vneg j = false) ∧ (∃ (Del : ℚ) (letter : B.Word → Fin (B.R.k - 2) → Bool), 0 < Del ∧ Function.Injective letter ∧ (∀ w τ (l : ℕ) (h : l + 1 < B.R.k - 1), (B.hcW w τ).v ⟨l, by omega⟩ - (B.hcW w τ).v ⟨l + 1, h⟩ = 4 * Del) ∧ ∀ w τ (l : ℕ) (h : l < B.R.k - 2), (B.hcW w τ).u ⟨l + 1, by omega⟩ = (B.hcW w τ).v ⟨l, by omega⟩ - 1 / 2 - (if letter w ⟨l, h⟩ then Del else 0)) := by
  obtain ⟨R, hRi, hRo, hR⟩ : ∃ R : Ranks, Function.Injective R.h ∧ R.o ^ 64 ≤ 2 ^ R.e ∧ 2 ≤ R.e := by
    refine ⟨Formalism.MainNotions.Inhab.Rt 0, Formalism.HC.frameCyc_h_injective 2 1, ?_, le_rfl⟩
    have h1 : (Formalism.MainNotions.Inhab.Rt 0).o = 1 := Formalism.HC.cyclicFrame_index 2
    rw [h1, one_pow]
    exact Nat.one_le_two_pow
  obtain ⟨H, -, -, -, hcc, hTT, -, hBB, hlev, hg, hπ, hp, hp'⟩ :=
    GlobalTheory.T.exists_host_congruence_primes R hRi hRo hR 0 (2 * R.f * R.k + 1) {0}
  have hk : 0 < R.k - 2 := by have := R.m_add_three_le_k; omega
  let c : Fin 2 → Fin (R.k - 2) → Bool := fun u _ => decide (u = 0)
  have hc : Function.Injective c := by
    intro u u' h
    have h0 := congrFun h ⟨0, hk⟩
    simp only [c, decide_eq_decide] at h0
    fin_cases u <;> fin_cases u' <;> simp_all
  obtain ⟨hcW, hW, P, hPR, hPH, hPW, hPc⟩ :=
    GlobalTheory.T.exists_harish_chandra_weights R H H.u0 hcc hlev hBB 2 (by norm_num) c 1 (R.t + 3)
      (fun _ => ((R.k - 2 : ℕ) : ℤ) * (4 * (1 : ℕ))) (fun _ => -1) (fun _ => 1) le_rfl (by omega)
      (fun _ => ⟨le_rfl, le_rfl, le_rfl⟩)
  obtain ⟨R', H', hcc', hlev', hBB', Wd, u₀, hcW', hv, hb, he, hf, hl⟩ := P
  dsimp only at hPR hPH hPW hPc
  subst hPR hPW
  have e1 : H' = H := eq_of_heq hPH
  have e2 : hcW' = hcW := eq_of_heq hPc
  subst e1 e2
  rename_i inst
  obtain ⟨a, ha1, ha2⟩ := exists_nat_bound_pre
    (fun x : Fin 2 × Fin (R'.m + 1) × Tau R' => ((Formalism.BasicNotions.Examples₂.lamOf (hcW' x.1 x.2.2) x.2.1.1).spread : ℝ))
    (2 * R'.f * R'.N R'.m + 1)
  let P : PreCh := @PreCh.mk R' H' hcc' hlev' hBB' (Fin 2) inst u₀ hcW' hv hb he hf hl
  obtain ⟨L, hL⟩ := GlobalTheory.T.exists_level_characters_large P (4 * a)
  obtain ⟨sp, hT, hY, hA, hV, hz, hD, -⟩ := GlobalTheory.Mem.exists_diagSpaces_ofCh P L
  choose πg hπ1 hπ2 hπ3 using hπ
  have hne : Nonempty (Tau R') := Fintype.card_pos_iff.1 (by
    rw [card_Tau H']; unfold Ranks.f Ranks.n; have := R'.ord_pos; positivity)
  refine ⟨Pre.ofCh P L sp hT hY hA hV hz, ⟨{
      piG := πg
      piG_K := hπ1
      piG_norm := hπ2
      piG_cong := hπ3
      piT := L.piT
      piT_K := L.piT_K
      piT_norm := L.piT_norm
      piT_cong := fun u => Ideal.mem_span_singleton.1 (L.piT_cong u)
      pde_split := ⟨?_, ?_⟩
      ccK_top := hcc'
      e_even := ?_
      hcW_inj := ?_
      a := a
      g_big := ?_
      T_gt := ?_
      a_gt := ?_
      spread_le := ?_ }⟩, ?_, ?_, hD, 1, c, one_pos, hc, ?_, ?_⟩
  · exact (GlobalTheory.HostSplit.ncard_placesOver H'.E H'.pde_prime).symm.trans
      (GlobalTheory.HostSplit.split_of_one_mod R' H' _ H'.pde_prime hp).1
  · exact (GlobalTheory.HostSplit.ncard_placesOver H'.E H'.pde'_prime).symm.trans
      (GlobalTheory.HostSplit.split_of_one_mod R' H' _ H'.pde'_prime hp').1
  · intro j
    refine UpperTheory.Mu.muq_of_const H' (Equiv.refl _)
      (1 + (j.1 : ℤ) * (2 * ((R'.t + 3 : ℕ) : ℤ)) + ((R'.t + 3 : ℕ) : ℤ)) (fun τ => ?_)
    show (hcW' u₀ τ).e j = _
    rw [((hW u₀ τ).2.1 j).2, ((hW u₀ τ).2.1 j).1]
    push_cast
    ring
  · show Function.Injective hcW'
    intro u u' h
    obtain ⟨τ⟩ := hne
    have h1 := (hW u τ).2.2.2 0 hk
    have h2 := (hW u' τ).2.2.2 0 hk
    rw [h, h2] at h1
    have h3 : (if c u' ⟨0, hk⟩ = true then ((1 : ℕ) : ℚ) else 0) = if c u ⟨0, hk⟩ = true then ((1 : ℕ) : ℚ) else 0 :=
      sub_right_injective h1
    clear h h1 h2
    revert h3
    simp only [c]
    revert u u'
    simp [Fin.forall_fin_two]
  · intro i
    have := hg i
    show 2 * R'.f * R'.k < H'.g i - 1
    omega
  · intro u
    have := hL u
    show 4 * (a : ℝ) < (L.T u : ℝ)
    exact_mod_cast this
  · show ((2 * R'.f * R'.N R'.m + 1 : ℕ) : ℝ) < 4 * (a : ℝ)
    exact_mod_cast ha1
  · intro u j hj τ
    exact ha2 (u, ⟨j, Nat.lt_succ_of_le hj⟩, τ)
  · show 2 ≤ @Fintype.card (Fin 2) inst
    rw [Subsingleton.elim inst (Fin.fintype 2), Fintype.card_fin]
  · show H'.TT.Nonempty
    rw [hTT]
    exact Finset.singleton_nonempty _
  · intro w τ l h
    have h' : l + 1 < R'.k - 1 := h
    show (hcW' w τ).v ⟨l, by omega⟩ - (hcW' w τ).v ⟨l + 1, h'⟩ = 4 * 1
    rw [(hW w τ).1, (hW w τ).1]
    have h3 : R'.k - 2 - l = (R'.k - 2 - (l + 1)) + 1 := by omega
    dsimp only
    rw [h3]
    push_cast
    ring
  · intro w τ l h
    have h1 := (hW w τ).2.2.2 l h
    rw [Nat.cast_one] at h1
    exact h1
end GlobalTheory.Mem
