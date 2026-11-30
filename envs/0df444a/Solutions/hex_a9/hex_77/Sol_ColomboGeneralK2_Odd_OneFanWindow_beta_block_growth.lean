-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.beta_block_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:25.804655+00:00
-- url     : https://prove2.me/submissions/f2a58ee0-6020-48bd-b5a0-fb7c499d1d7e

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_0c.hex_0b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_strictMono_fin_add_le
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

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D) (hq : 0 < W.q) (t : Fin W.q) :
    (D.beta ⟨W.c + (t : Nat), by
      have := W.cq_le
      have := t.isLt
      omega⟩ : Nat) + (W.q - 1 - (t : Nat)) ≤
      (D.beta (W.lastLabel hq) : Nat) := by
  have htarget : W.c + (t : Nat) + (W.q - 1 - (t : Nat)) =
      W.c + W.q - 1 := by
    have := t.isLt
    omega
  have h := FanMinorWindow.strictMono_fin_add_le D.beta D.beta_strictMono
    ⟨W.c + (t : Nat), by
      have := W.cq_le
      have := t.isLt
      omega⟩
    (W.q - 1 - (t : Nat)) (by
      rw [htarget]
      have := W.cq_le
      omega)
  simpa [lastLabel, htarget] using h
end ColomboGeneralK2.Odd.OneFanWindow
