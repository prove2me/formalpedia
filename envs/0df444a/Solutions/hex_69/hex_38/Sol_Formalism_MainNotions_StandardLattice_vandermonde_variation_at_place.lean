-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.vandermonde_variation_at_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:43:23.396047+00:00
-- url     : https://prove2.me/submissions/9f402510-d560-483b-ae42-4fbb9a489a95

import Definitions.hex_c9.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LemmaFiveOneOfTheoremTwo
import Definitions.hex_11.hex_63.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LogVandermondeVariationGeneric
import Theorems.hex_d9.hex_cd.Thm_Formalism_MainNotions_StandardLattice_log_vandermonde_variation_of_separated
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
open NumberField Formalism.BasicNotions Finset
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (sc : Scale) (C0 CY Δ : ℝ) (w : ℕ → D.what₂.Tau → ℝ) (hA : DataA D sc C0 CY Δ w)
    (u u' : D.what₂.Word) (ρ : D.what₂.Tau) :
    |Real.log (vand (uColR D u ρ)) - Real.log (vand (uColR D u' ρ))| ≤
      1 / 4 + 2 / 3 * D.R.k * (1 + Real.log D.R.k) := by
  obtain ⟨⟨-, -, -, -, -, -, hΔ1, hv, hvstep, hmid, -, hnt, -⟩, ⟨-, -, hm44, hmk, -, -, -, htop⟩⟩ := hA
  have hk44 : 44 ≤ D.R.k := le_trans hm44 hmk
  have hkpos : 0 < D.R.k := by omega
  have h0 : 0 < Δ := by linarith
  have hK : (44 : ℝ) ≤ (D.R.k : ℝ) := by exact_mod_cast hk44
  have hu : ∀ w (i : Fin D.R.k), uColR D w ρ i = uN D w ρ i.val := by
    intro w i
    simp [uColR, uN]
  have hfirst : uN D u ρ 0 = uN D u' ρ 0 := by
    have h := (D.hcW_first u ρ hkpos).trans (D.hcW_first u' ρ hkpos).symm
    simp only [uN, dif_pos hkpos]
    exact congrArg (fun q : ℚ => (q : ℝ)) h
  have hlast : uN D u ρ (D.R.k - 1) = uN D u' ρ (D.R.k - 1) := by
    have h1 : D.R.k - 1 < D.R.k := by omega
    have h := (D.hcW_last u ρ hkpos).trans (D.hcW_last u' ρ hkpos).symm
    simp only [uN, dif_pos h1]
    exact congrArg (fun q : ℚ => (q : ℝ)) h
  have hchain : ∀ i j : ℕ, i ≤ j → j < D.R.k - 1 →
      vN D ρ i - vN D ρ j = 4 * Δ * ((j : ℝ) - (i : ℝ)) := by
    intro i j
    induction j with
    | zero =>
      intro hij _
      have : i = 0 := by omega
      subst this
      simp
    | succ n ih =>
      intro hij hj
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        simp
      · have h1 := ih (by omega) (by omega)
        have h2 := hvstep ρ n (by omega)
        push_cast
        linarith
  have hV0 : 0 ≤ vN D ρ 0 := (hv ρ 0 (by omega)).1
  have hmidR : ∀ w l, 1 ≤ l → l ≤ D.R.k - 2 →
      vN D ρ 0 - 4 * Δ * ((l : ℝ) - 1) - 1 / 2 - Δ ≤ uN D w ρ l ∧
      uN D w ρ l ≤ vN D ρ 0 - 4 * Δ * ((l : ℝ) - 1) - 1 / 2 := by
    intro w l h1 h2
    have hc := hchain 0 (l - 1) (by omega) (by omega)
    rw [Nat.cast_sub h1, Nat.cast_one, Nat.cast_zero] at hc
    rcases hmid w ρ l h1 h2 with h | h <;> exact ⟨by linarith, by linarith⟩
  have hVl : ∀ l, 1 ≤ l → l ≤ D.R.k - 2 → 4 * Δ * ((l : ℝ) - 1) ≤ vN D ρ 0 := by
    intro l h1 h2
    have hc := hchain 0 (l - 1) (by omega) (by omega)
    rw [Nat.cast_sub h1, Nat.cast_one, Nat.cast_zero] at hc
    have := (hv ρ (l - 1) (by omega)).1
    linarith
  have hK2 : ((D.R.k - 2 : ℕ) : ℝ) = (D.R.k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hK1 : ((D.R.k - 1 : ℕ) : ℝ) = (D.R.k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hlastR : ∀ w, ¬ IsTop D ρ →
      uN D w ρ (D.R.k - 1) = vN D ρ 0 - 4 * Δ * ((D.R.k : ℝ) - 2) - 1 / 2 := by
    intro w hT
    have hc := hchain 0 (D.R.k - 2) (by omega) (by omega)
    rw [hK2, Nat.cast_zero] at hc
    rw [(hnt w ρ hT).2.2]
    linarith
  have hu0 : ∀ w, (D.R.k : ℝ) * (4 * Δ) ≤ uN D w ρ 0 - vN D ρ 0 := by
    intro w
    by_cases hT : IsTop D ρ
    · exact (htop w ρ hT).1
    · exact (hnt w ρ hT).1
  have hKΔ : 0 ≤ (D.R.k : ℝ) * (4 * Δ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  refine log_vandermonde_variation_of_separated D.R.k Δ _ _ h0 ?_ ?_
  · intro a b ha hab
    simp only [hu]
    rw [ha]
    have hab' : a.val < b.val := hab
    have hb := b.isLt
    have hb1 : (1 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast (show 1 ≤ b.val by omega)
    have hub : ∀ w, uN D w ρ b.val ≤ vN D ρ 0 := by
      intro w
      rcases Nat.lt_or_ge b.val (D.R.k - 1) with hj | hj
      · have h1 := (hmidR w b.val (by omega) (by omega)).2
        have hp : 0 ≤ Δ * ((b.val : ℝ) - 1) := mul_nonneg h0.le (by linarith)
        linarith
      · have hbe : b.val = D.R.k - 1 := by omega
        rw [hbe]
        by_cases hT : IsTop D ρ
        · have := (htop w ρ hT).2
          linarith
        · rw [hlastR w hT]
          have hp : 0 ≤ Δ * ((D.R.k : ℝ) - 2) := mul_nonneg h0.le (by linarith)
          linarith
    have hdiff : |uN D u' ρ b.val - uN D u ρ b.val| ≤ Δ := by
      rcases Nat.lt_or_ge b.val (D.R.k - 1) with hj | hj
      · have h1 := hmidR u b.val (by omega) (by omega)
        have h2 := hmidR u' b.val (by omega) (by omega)
        rw [abs_le]
        constructor <;> linarith
      · have hbe : b.val = D.R.k - 1 := by omega
        rw [hbe, hlast, sub_self, abs_zero]
        linarith
    refine ⟨by linarith [hu0 u, hub u], by linarith [hu0 u', hub u'], ?_⟩
    have e3 : (uN D u ρ 0 - uN D u ρ b.val) - (uN D u' ρ 0 - uN D u' ρ b.val) =
        uN D u' ρ b.val - uN D u ρ b.val := by
      rw [hfirst]
      ring
    rw [e3]
    exact hdiff
  · intro a b ha hab
    simp only [hu]
    have hab' : a.val < b.val := hab
    have hb := b.isLt
    have hai : (1 : ℝ) ≤ (a.val : ℝ) := by exact_mod_cast ha
    have hji : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
      have := Nat.succ_le_of_lt hab'
      exact_mod_cast this
    have hA1 := hmidR u a.val ha (by omega)
    have hA2 := hmidR u' a.val ha (by omega)
    have hVa := hVl a.val ha (by omega)
    rcases Nat.lt_or_ge b.val (D.R.k - 1) with hj | hj
    · have hB1 := hmidR u b.val (by omega) (by omega)
      have hB2 := hmidR u' b.val (by omega) (by omega)
      have hp : 0 ≤ Δ * ((b.val : ℝ) - (a.val : ℝ) - 1) := mul_nonneg h0.le (by linarith)
      refine ⟨by linarith, by linarith, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    · have hbe : b.val = D.R.k - 1 := by omega
      rw [hbe] at hji ⊢
      rw [hK1] at hji ⊢
      have hd : |uN D u ρ a.val - uN D u' ρ a.val| ≤ Δ := by
        rw [abs_le]
        constructor <;> linarith
      have e3 : (uN D u ρ a.val - uN D u ρ (D.R.k - 1)) - (uN D u' ρ a.val - uN D u' ρ (D.R.k - 1)) =
          uN D u ρ a.val - uN D u' ρ a.val := by
        rw [hlast]
        ring
      by_cases hT : IsTop D ρ
      · have hL1 := (htop u ρ hT).2
        have hL2 := (htop u' ρ hT).2
        have hp2 : ((D.R.k : ℝ) - 1) * 1 ≤ ((D.R.k : ℝ) - 1) * Δ :=
          mul_le_mul_of_nonneg_left hΔ1 (by linarith)
        have hp3 : 0 ≤ Δ * ((a.val : ℝ) - 1) := mul_nonneg h0.le (by linarith)
        refine ⟨by linarith, by linarith, ?_⟩
        rw [e3]
        linarith
      · have hL1 := hlastR u hT
        have hL2 := hlastR u' hT
        have hp : 0 ≤ Δ * ((D.R.k : ℝ) - 2 - (a.val : ℝ)) := mul_nonneg h0.le (by linarith)
        refine ⟨by linarith, by linarith, ?_⟩
        rw [e3]
        linarith
end Formalism.MainNotions.StandardLattice
