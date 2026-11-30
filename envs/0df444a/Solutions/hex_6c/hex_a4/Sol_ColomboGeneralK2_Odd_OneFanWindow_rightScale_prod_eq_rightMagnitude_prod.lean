-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.rightScale_prod_eq_rightMagnitude_prod
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:53.811924+00:00
-- url     : https://prove2.me/submissions/98c00142-fa66-4024-be0e-e1ce18a6be30

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_58.hex_52.Thm_ColomboGeneralK2_Odd_OneFanWindow_rootAt_eq_openKnot
import Theorems.hex_cf.hex_c2.Thm_ColomboGeneralK2_Odd_OneFanWindow_smallCommon_eq_negPow_mul_rightMagnitude
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.mergeOpenIndex_val
attribute [local simp] ColomboGeneralK2.Odd.TwoFanData.openKnot_mergeOpenIndex
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rows_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.firstLabel_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.lastLabel_val
attribute [local simp] ColomboGeneralK2.Odd.OneFanWindow.rootAt_eq_openKnot

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D)
    (hqpos : 0 < W.q) (hq : W.q ≤ m - 1) :
    (Finset.univ.prod W.rightScale) =
      Finset.univ.prod (fun p ↦ W.smallCommonRightMagnitude (W.rightPoints p)) := by
  let r : Nat := m - 1 - W.q
  have hm := D.hm
  have hd : m - 2 = (W.q - 1) + r := by
    dsimp [r]
    omega
  have hexp : (m - 2) * W.q + r * W.q =
      W.q * (W.q - 1) + 2 * (r * W.q) := by
    rw [hd]
    ring
  have heven : Even ((m - 2) * W.q + r * W.q) := by
    rw [hexp]
    exact (Nat.even_mul_pred_self W.q).add (even_two_mul _)
  have hsign : ((-1 : ℝ) ^ (m - 2)) ^ W.q * ((-1 : ℝ) ^ r) ^ W.q = 1 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    exact heven.neg_one_pow
  change (Finset.univ.prod (fun p ↦
    ((-1 : ℝ) ^ (m - 2) * W.smallCommon (W.rightPoints p)))) = _
  rw [Finset.prod_mul_distrib]
  simp_rw [W.smallCommon_eq_negPow_mul_rightMagnitude hq]
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show m - 1 - W.q = r by rfl]
  rw [← mul_assoc, hsign, one_mul]
end ColomboGeneralK2.Odd.OneFanWindow
