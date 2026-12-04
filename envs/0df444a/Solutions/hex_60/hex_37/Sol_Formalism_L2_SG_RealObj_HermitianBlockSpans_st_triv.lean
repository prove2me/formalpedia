-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.HermitianBlockSpans.st_triv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:38:11.349309+00:00
-- url     : https://prove2.me/submissions/2438d48b-56bb-47cd-8292-769e9e540097

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_75.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianBlockSpans
import Theorems.hex_f5.hex_78.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_hJ_sub_left
import Theorems.hex_0c.hex_6b.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_hJ_sub_right
import Theorems.hex_64.hex_2f.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_hJ_sum_right
import Theorems.hex_cf.hex_ad.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_zero_of_perp_right
import Theorems.hex_01.hex_63.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_zero_of_perp_left
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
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
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.HermitianBlockSpans
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)
variable {r : ℕ}
namespace Formalism.L2.SG.RealObj.HermitianBlockSpans
theorem _root_.solution (e e' : Fin r → Fin n → ℂ) (s : Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ x y, hJ ε (s *ᵥ x) (s *ᵥ y) = hJ ε x y)
    (h1 : ∀ a : Fin r, (s - 1) *ᵥ e a ∈ spanLt e a.1) (h1' : ∀ a : Fin r, (s - 1) *ᵥ e' a ∈ spanLt e' a.1)
    (h2 : ∀ y, (∀ a, hJ ε (e a) y = 0) → (s - 1) *ᵥ y ∈ spanLt e r)
    (hD : ∀ l (hl : l ≤ r), 1 ≤ l →
      (blk ε e e' hl).det ≠ 0) :
    s = 1 := by
  have hD' : ∀ l (hl : l ≤ r),
      l = 0 ∨ (blk ε e e' hl).det ≠ 0 :=
    fun l hl => by
      rcases Nat.eq_zero_or_pos l with h | h
      · exact Or.inl h
      · exact Or.inr (hD l hl h)
  have hsub : ∀ v : Fin n → ℂ, (s - 1) *ᵥ v = s *ᵥ v - v := fun v => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]

  have step : ∀ a : ℕ, a ≤ r → ∀ c : Fin r, c.1 < a → s *ᵥ e c = e c ∧ s *ᵥ e' c = e' c := by
    intro a
    induction a with
    | zero => intro _ c hc; exact absurd hc (Nat.not_lt_zero _)
    | succ a ih =>
      intro ha c hc
      have ha' : a ≤ r := Nat.le_of_succ_le ha
      have IH := ih ha'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hlt | heq
      · exact IH c hlt
      · have hca : c.1 = a := heq
        constructor
        · have hx := h1 c
          rw [hca] at hx
          have := zero_of_perp_left ε e e' ha' (hD' a ha') hx fun b => by
            have hb := (IH (Fin.castLE ha' b) b.2).2
            rw [hsub, hJ_sub_left, ← hb, hU, hb, sub_self]
          rw [hsub, sub_eq_zero] at this
          exact this
        · have hx := h1' c
          rw [hca] at hx
          have := zero_of_perp_right ε e e' ha' (hD' a ha') hx fun b => by
            have hb := (IH (Fin.castLE ha' b) b.2).1
            rw [hsub, hJ_sub_right, ← hb, hU, hb, sub_self]
          rw [hsub, sub_eq_zero] at this
          exact this
  have hfix : ∀ c : Fin r, s *ᵥ e c = e c ∧ s *ᵥ e' c = e' c := fun c => step r le_rfl c c.2

  ext i j
  suffices hall : ∀ y : Fin n → ℂ, s *ᵥ y = y by
    have := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using this
  intro y
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have hy := h2 y (fun a => a.elim0)
    have h0 : spanLt e 0 = ⊥ := by
      unfold spanLt
      simp
    rw [h0, Submodule.mem_bot, hsub, sub_eq_zero] at hy
    exact hy
  · let M : Matrix (Fin r) (Fin r) ℂ := fun b c => hJ ε (e b) (e' c)
    have hMdet : M.det ≠ 0 := hD r le_rfl hr
    let lam : Fin r → ℂ := M⁻¹ *ᵥ fun b => hJ ε (e b) y
    let x' : Fin n → ℂ := ∑ c, lam c • e' c
    have hMl : M *ᵥ lam = fun b => hJ ε (e b) y := by
      simp only [lam, Matrix.mulVec_mulVec]
      rw [Matrix.mul_nonsing_inv _ (Ne.isUnit hMdet), Matrix.one_mulVec]
    have hperp : ∀ b, hJ ε (e b) (y - x') = 0 := by
      intro b
      rw [hJ_sub_right, hJ_sum_right]
      have := congrFun hMl b
      simp only [Matrix.mulVec, dotProduct, M] at this
      rw [← this]
      simp only [mul_comm, sub_self]
    have hx'fix : s *ᵥ x' = x' := by
      simp only [x', Matrix.mulVec_sum, Matrix.mulVec_smul, (hfix _).2]
    have hw : (s - 1) *ᵥ y ∈ spanLt e r := by
      have := h2 (y - x') hperp
      rwa [Matrix.mulVec_sub, hsub x', hx'fix, sub_self, sub_zero] at this
    have hw0 := zero_of_perp_left ε e e' le_rfl (hD' r le_rfl) hw fun b => by
      have hb := (hfix (Fin.castLE le_rfl b)).2
      rw [hsub, hJ_sub_left, ← hb, hU, hb, sub_self]
    rw [hsub, sub_eq_zero] at hw0
    exact hw0
end Formalism.L2.SG.RealObj.HermitianBlockSpans
