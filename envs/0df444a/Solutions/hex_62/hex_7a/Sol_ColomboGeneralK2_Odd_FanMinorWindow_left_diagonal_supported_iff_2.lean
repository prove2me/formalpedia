-- Prove2me | solution 2 for ColomboGeneralK2.Odd.FanMinorWindow.left_diagonal_supported_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:26:46.66814+00:00
-- url     : https://prove2.me/submissions/242a5668-a247-490e-81b8-c042a531b855

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_8a.hex_52.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_left_eq
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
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
theorem _root_.solution (W : FanMinorWindow D) (t : Fin W.ell) :
    ((twoFanCoefficientMatrix_intervalSupport D).lo
        (W.fanCols (Fin.castAdd W.b t)) ≤
      W.fanRows (Fin.castAdd W.b t) ∧
      W.fanRows (Fin.castAdd W.b t) ≤
        (twoFanCoefficientMatrix_intervalSupport D).hi
          (W.fanCols (Fin.castAdd W.b t))) ↔
      W.rho + (t : Nat) ≤
        (D.alpha ⟨m - W.ell + (t : Nat), by
          have := W.ell_le
          have := t.isLt
          omega⟩ : Nat) := by
  rw [W.fanCols_left_eq t]
  have hrow : (W.fanRows (Fin.castAdd W.b t) : Nat) = W.rho + (t : Nat) := by
    simpa using W.fanRows_val (Fin.castAdd W.b t)
  simp only [twoFanCoefficientMatrix_intervalSupport, TwoFanData.coefficientLo,
    TwoFanData.coefficientHi, Equiv.symm_apply_apply, Fin.le_iff_val_le_val, hrow]
  omega
end ColomboGeneralK2.Odd.FanMinorWindow
