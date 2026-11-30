-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.minor_pos_of_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:36:32.822789+00:00
-- url     : https://prove2.me/submissions/e002d984-b972-4fb9-bbd1-e1a8a21a1eef

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Theorems.hex_7c.hex_1b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_side
import Theorems.hex_6a.hex_91.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_side
import Theorems.hex_91.hex_cd.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_q
import Theorems.hex_60.hex_30.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_q
import Theorems.hex_22.hex_f6.Thm_ColomboGeneralK2_Odd_OneFanWindow_leftFull_minor_pos
import Theorems.hex_5f.hex_9a.Thm_ColomboGeneralK2_Odd_OneFanWindow_rightFull_minor_pos
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_c8.hex_4c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_bl_params
import Theorems.hex_25.hex_69.Thm_ColomboGeneralK2_Odd_FanMinorWindow_br_params
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0c.hex_d3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_params
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_cb.hex_ca.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_params
import Theorems.hex_4c.hex_e0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tr_params
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_40.hex_bc.Thm_ColomboGeneralK2_Odd_OneFanWindow_left_full_endpoint
import Theorems.hex_f1.hex_bb.Thm_ColomboGeneralK2_Odd_OneFanWindow_left_minor_pos_of_small
import Theorems.hex_d1.hex_bd.Thm_ColomboGeneralK2_Odd_OneFanWindow_minor_pos_of_q_eq_zero
import Theorems.hex_f6.hex_e8.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_full_endpoint
import Theorems.hex_d4.hex_05.Thm_ColomboGeneralK2_Odd_OneFanWindow_right_minor_pos_of_small
import Theorems.hex_58.hex_52.Thm_ColomboGeneralK2_Odd_OneFanWindow_rootAt_eq_openKnot
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.bl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.br_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.mid_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.seamKnot_slide
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.tl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.tr_params
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.firstLabel_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.lastLabel_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rootAt_eq_openKnot
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rows_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_succ
attribute [local simp] ColomboGeneralK2.OddPlucker.frontPerm_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qBigJOneP_zero
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_addTwo
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_one
attribute [local simp] ColomboGeneralK2.OddPlucker.qRow_zero


attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_side
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_side
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_q
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_q

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) : 0 < W.minor := by
  by_cases hq0 : W.q = 0
  · exact W.minor_pos_of_q_eq_zero hq0
  have hqpos : 0 < W.q := Nat.pos_of_ne_zero hq0
  have hqle : W.q ≤ m := by
    have := W.cq_le
    omega
  cases hside : W.side with
  | left =>
      by_cases hsmall : W.q ≤ m - 1
      · exact W.left_minor_pos_of_small hside hqpos hsmall hsupp
      · have hqeq : W.q = m := by omega
        obtain ⟨hc, hrho⟩ := W.left_full_endpoint hside hqeq hsupp
        have hW : W = leftFullWindow D := by
          obtain ⟨side, c, q, rho, hcq, hrows⟩ := W
          dsimp only at hside hqeq hc hrho ⊢
          subst side
          subst c
          subst q
          subst rho
          rfl
        rw [hW]
        exact leftFull_minor_pos D
  | right =>
      by_cases hsmall : W.q ≤ m - 1
      · exact W.right_minor_pos_of_small hside hqpos hsmall hsupp
      · have hqeq : W.q = m := by omega
        obtain ⟨hc, hrho⟩ := W.right_full_endpoint hside hqeq hsupp
        have hW : W = rightFullWindow D := by
          obtain ⟨side, c, q, rho, hcq, hrows⟩ := W
          dsimp only at hside hqeq hc hrho ⊢
          subst side
          subst c
          subst q
          subst rho
          rfl
        rw [hW]
        exact rightFull_minor_pos D
end ColomboGeneralK2.Odd.OneFanWindow
