-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.sizeStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:12:15.923148+00:00
-- url     : https://prove2.me/submissions/4eeb23b5-3aa4-4b3a-ad44-70f240bf2d23

import Definitions.hex_30.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTwo
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
import Theorems.hex_d8.hex_94.Thm_Formalism_MainNotions_TestSideCounting_num_size2
import Theorems.hex_c7.hex_d6.Thm_Formalism_MainNotions_TestSideCounting_log_size_bound_le
import Theorems.hex_7c.hex_83.Thm_Formalism_MainNotions_TestSideCounting_lastIdx_eq
import Theorems.hex_f0.hex_29.Thm_Formalism_MainNotions_TestSideCounting_ellWt_zero
import Theorems.hex_ab.hex_5f.Thm_Formalism_MainNotions_TestSideCounting_ellWt_flat
import Theorems.hex_db.hex_87.Thm_Formalism_CountingSumsFrames_IntervalBounds_log_size_bound_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_45.hex_16.Thm_Formalism_MainNotions_Pf14_flatDeg_bounds
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_de.hex_3e.Thm_Formalism_MainNotions_Pf14_rank_mul_conductor_div_le_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_b0.Thm_Formalism_MainNotions_TestSideCounting_lamAt_congr
import Theorems.hex_82.hex_b5.Thm_Formalism_MainNotions_TestSideCounting_lamAt_zero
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (C : ℝ) (hC : 2 ≤ C) : SizeStep C 4 := by
  intro p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar H
  have hkc := rank_mul_conductor_div_le_one hC H
  obtain ⟨hp, hr, _, hN1, hW, hY, _, hk, _, hD, hc, hsz⟩ := H
  have hm2 : 2 ≤ m := by omega
  have hN1pos : 1 ≤ orbitWindowCount r de h x := by unfold orbitWindowCount; omega
  have hNnat : 1 ≤ TT.card := by
    rcases Nat.eq_zero_or_pos TT.card with h0' | h0'
    · rw [h0', Nat.mul_zero] at hN1
      have : 0 < orbitWindowCount r de h x ^ 2 := by positivity
      omega
    · exact h0'
  have hN : (1 : ℝ) ≤ (TT.card : ℝ) := by exact_mod_cast hNnat
  have hk1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
    have : 1 ≤ m + 1 := by omega
    exact_mod_cast this
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hp1 : (1 : ℝ) < p := by
    have : 1 < p := by omega
    exact_mod_cast this
  have hQ : (1 : ℝ) ≤ (p : ℝ) ^ goodG' r de h x := one_le_pow₀ hp1.le
  have hY2 : (2 : ℝ) ≤ Y := le_trans hr2 hY
  have hc0 : (0 : ℝ) ≤ c0 := Nat.cast_nonneg _
  have hz : (0 : ℝ) ≤ 2 * (r : ℝ) * n' * cpp := by positivity
  have hcS : (8 : ℝ) ≤ cStar := by
    have : 8 ≤ cStar := by omega
    exact_mod_cast this
  have h8 := num_size2 C _ _ _ _ _ _ _ Y a hC hk1 hr2 hN hQ hcS hc0 hz hY2 hsz
  have ha8 : 8 ≤ a := by linarith
  have hapos : 0 < a := by linarith
  have hkc' : ((m + 1 : ℕ) : ℝ) * c0 ≤ a := by rwa [div_le_one hapos] at hkc
  have hc0a : (c0 : ℝ) ≤ a := le_trans (le_mul_of_one_le_left hc0 hk1) hkc'
  have hsq : 4 * a ≤ a ^ 2 := by nlinarith
  have A := log_size_bound_le p n' m TT (topW TT lam0) a (by omega) (by linarith)
    (fun s hs => by rw [lamAt_zero (by simp [topW, hs])]; exact ellWt_zero m)
    (fun s hs => by
      rw [lamAt_congr (show topW TT lam0 s = lam0 s by simp [topW, hs])]
      obtain ⟨hb, hdom, hw⟩ := hW
      obtain ⟨e0, elast, _⟩ := (hb s).1 hs
      obtain ⟨w1, w2, hb0, hbc⟩ := hw s hs
      have hzz : lamAt lam0 s 0 - lamAt lam0 s (Fin.last m) = aT s + bT s := by
        unfold lamAt
        split_ifs
        · rw [e0, elast]; ring
        · simp only [Fin.rev_zero, Fin.rev_last]
          rw [e0, elast]; ring
      have haT : 0 ≤ aT s := by
        have : (0 : ℝ) ≤ (aT s : ℝ) := by
          have : (0 : ℝ) ≤ cpp := Nat.cast_nonneg _
          linarith
        exact_mod_cast this
      have e1 : ((ellWt (lamAt lam0 s) : ℕ) : ℝ) = ((aT s + bT s : ℤ) : ℝ) := by
        unfold ellWt
        rw [lastIdx_eq, hzz, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      have hbT : (bT s : ℝ) ≤ c0 := by
        have : bT s ≤ c0 := by omega
        exact_mod_cast this
      have hcp : (0 : ℝ) ≤ cpp := Nat.cast_nonneg _
      rw [e1]
      push_cast
      push_cast at h8
      linarith)
  have B := log_size_bound_le p n' m TT (flW (m := m) (dT TT lam0)) a (by omega) (by linarith)
    (fun s hs => by rw [ellWt_flat (by omega)]; simp [dT, hs])
    (fun s hs => by
      rw [ellWt_flat (by omega)]
      have := (flatDeg_bounds hm2 hapos.le hW s hs).2
      simp only [dT, if_pos hs]
      push_cast
      push_cast at h8
      linarith)
  rw [Nat.cast_add]
  linarith
end Formalism.MainNotions.TestSideCounting
