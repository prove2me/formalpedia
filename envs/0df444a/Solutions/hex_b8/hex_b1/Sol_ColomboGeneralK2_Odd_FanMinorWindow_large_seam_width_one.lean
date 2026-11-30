-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.large_seam_width_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:05.860805+00:00
-- url     : https://prove2.me/submissions/a0e5fde0-79ab-40ff-b66b-d5f79891d0c1

import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_42.hex_88.Def_ColomboGeneralK2_OddTwoFanWidthOne
import Theorems.hex_48.hex_3b.Thm_ColomboGeneralK2_Odd_TwoFanData_alpha_le_beta_pred_add_one
import Theorems.hex_a0.hex_15.Thm_ColomboGeneralK2_Odd_FanMinorWindow_beta_succ_le
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_0c.hex_0b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_strictMono_fin_add_le
import Theorems.hex_d9.hex_c0.Thm_ColomboGeneralK2_Odd_TwoFanData_alpha_zero
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove



set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : m ≤ W.q) :
    W.upper hell ≤ W.lower hb + 1 := by
  let a : Fin m := W.firstLeft hell
  let h : Fin m := W.lastRight hb
  have ha_val : (a : Nat) = m - W.ell := by
    simp [a, firstLeft]
  have hh_val : (h : Nat) = W.c + W.b - 1 := by
    simp [h, lastRight]
  have hell_le := W.ell_le
  have hcb := W.cb_le
  have hbeta_floor := beta_succ_le (D := D) h
  have hq_bound : W.q ≤ m + (D.beta h : Nat) := by
    unfold q
    omega
  by_cases ha0 : (a : Nat) = 0
  · have ha_eq : a = ⟨0, by have hm := D.hm; omega⟩ := by
      apply Fin.ext
      exact ha0
    unfold upper lower
    change (D.alpha a : Nat) ≤
      (m + (D.beta h : Nat) - W.q) + 1
    rw [ha_eq]
    rw [D.alpha_zero]
    exact Nat.zero_le _
  · have ha_pos : 0 < (a : Nat) := Nat.pos_of_ne_zero ha0
    have ha_lt : (a : Nat) < m := a.isLt
    let ap : Fin m := ⟨(a : Nat) - 1, by omega⟩
    have hadj := D.alpha_le_beta_pred_add_one (a : Nat) ha_pos ha_lt
    have hadj' : (D.alpha a : Nat) ≤ (D.beta ap : Nat) + 1 := by
      simpa [ap] using hadj
    have hb_ge_a : (a : Nat) ≤ W.b := by
      unfold q at hq
      omega
    have hap_le_h : ap ≤ h := by
      apply Fin.le_iff_val_le_val.mpr
      dsimp [ap]
      omega
    have hbeta_mono : (D.beta ap : Nat) ≤ (D.beta h : Nat) :=
      D.beta_strictMono.monotone hap_le_h
    have hbeta_growth : (D.beta ap : Nat) +
        ((h : Nat) - (ap : Nat)) ≤ (D.beta h : Nat) := by
      have hdist : (ap : Nat) + ((h : Nat) - (ap : Nat)) < m := by
        rw [Nat.add_sub_of_le (Fin.le_iff_val_le_val.mp hap_le_h)]
        exact h.isLt
      simpa [Nat.add_sub_of_le (Fin.le_iff_val_le_val.mp hap_le_h)] using
        strictMono_fin_add_le D.beta D.beta_strictMono ap
          ((h : Nat) - (ap : Nat)) hdist
    have hap_val : (ap : Nat) = (a : Nat) - 1 := rfl
    have hdist_val : (h : Nat) - (ap : Nat) =
        W.c + W.b - (a : Nat) := by
      omega
    rw [hdist_val] at hbeta_growth
    unfold upper lower
    change (D.alpha a : Nat) ≤
      (m + (D.beta h : Nat) - W.q) + 1
    unfold q at hq_bound ⊢
    omega
end ColomboGeneralK2.Odd.FanMinorWindow
