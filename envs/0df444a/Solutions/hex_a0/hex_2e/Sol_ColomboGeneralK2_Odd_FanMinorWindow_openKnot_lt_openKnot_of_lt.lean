-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.openKnot_lt_openKnot_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:16.338443+00:00
-- url     : https://prove2.me/submissions/cc38dab0-b7ed-410a-bc1d-751b66c3b926

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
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


attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.seamKnot_slide

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (D : TwoFanData m)
    (a b : Fin (4 * m - 2)) (hab : a < b)
    (ha : (a : Nat) < 3 * m - 1) (hb : m - 1 ≤ (b : Nat)) :
    D.openKnot a < D.openKnot b := by
  unfold TwoFanData.openKnot
  by_cases hA : (a : Nat) < m - 1
  · simp only [dif_pos hA]
    have hnotB : ¬ (b : Nat) < m - 1 := by omega
    simp only [dif_neg hnotB]
    by_cases hBZ : (b : Nat) < 3 * m - 1
    · simp only [dif_pos hBZ]
      exact D.leftAnchor_lt _
    · simp only [dif_neg hBZ]
      let z0 : Fin (2 * m) := ⟨0, by have hm := D.hm; omega⟩
      exact lt_trans (D.leftAnchor_lt z0) (D.lt_rightAnchor z0)
  · simp only [dif_neg hA, dif_pos ha]
    have hnotB : ¬ (b : Nat) < m - 1 := by omega
    simp only [dif_neg hnotB]
    by_cases hBZ : (b : Nat) < 3 * m - 1
    · simp only [dif_pos hBZ]
      apply D.z_strict
      change (a : Nat) - (m - 1) < (b : Nat) - (m - 1)
      omega
    · simp only [dif_neg hBZ]
      exact D.lt_rightAnchor _
end ColomboGeneralK2.Odd.FanMinorWindow
