-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.beta_succ_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:44:34.279868+00:00
-- url     : https://prove2.me/submissions/5db59f41-c57e-4d39-a587-4fa50b85d123

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_0c.hex_0b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_strictMono_fin_add_le
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_9b.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_alpha_lt_beta
import Theorems.hex_d9.hex_c0.Thm_ColomboGeneralK2_Odd_TwoFanData_alpha_zero
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_gapSlot
attribute [local simp] ColomboGeneralK2.Odd.insertGapOrderEmb_apply_succAbove


attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (j : Fin m) : (j : Nat) + 1 ≤ (D.beta j : Nat) := by
  let z : Fin m := ⟨0, by have hm := D.hm; omega⟩
  have hbeta0 : 1 ≤ (D.beta z : Nat) := by
    have hpair := D.alpha_lt_beta z
    have halpha : (D.alpha z : Nat) = 0 := by
      simpa [z] using congrArg Fin.val D.alpha_zero
    omega
  have hgrowth := strictMono_fin_add_le D.beta D.beta_strictMono z (j : Nat) (by
    change 0 + (j : Nat) < m
    omega)
  change (j : Nat) + 1 ≤ (D.beta j : Nat)
  have hzval : (z : Nat) = 0 := rfl
  simpa [z, Nat.zero_add, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    le_trans (Nat.add_le_add_right hbeta0 (j : Nat)) hgrowth
end ColomboGeneralK2.Odd.FanMinorWindow
