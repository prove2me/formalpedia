-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.mid_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:48:40.416502+00:00
-- url     : https://prove2.me/submissions/8cf9d193-0aaa-49bb-a3a5-12936f93b692

import Definitions.hex_42.hex_88.Def_ColomboGeneralK2_OddTwoFanWidthOne
import Definitions.hex_88.hex_7a.Def_ColomboGeneralK2_OddTwoFanWindowDJ
import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Theorems.hex_ce.hex_97.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_diagonalSupported
import Theorems.hex_dc.hex_e6.Thm_ColomboGeneralK2_Odd_FanMinorWindow_br_diagonalSupported
import Theorems.hex_42.hex_05.Thm_ColomboGeneralK2_OddPlucker_frontPerm_succ
import Theorems.hex_74.hex_ea.Thm_ColomboGeneralK2_OddPlucker_frontPerm_zero
import Theorems.hex_3a.hex_6e.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_addTwo
import Theorems.hex_c9.hex_be.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_one
import Theorems.hex_18.hex_ae.Thm_ColomboGeneralK2_OddPlucker_qBigJOneP_zero
import Theorems.hex_78.hex_16.Thm_ColomboGeneralK2_OddPlucker_qRow_addTwo
import Theorems.hex_bb.hex_b7.Thm_ColomboGeneralK2_OddPlucker_qRow_one
import Theorems.hex_89.hex_57.Thm_ColomboGeneralK2_OddPlucker_qRow_zero
import Theorems.hex_a0.hex_15.Thm_ColomboGeneralK2_Odd_FanMinorWindow_beta_succ_le
import Theorems.hex_c8.hex_4c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_bl_params
import Theorems.hex_25.hex_69.Thm_ColomboGeneralK2_Odd_FanMinorWindow_br_params
import Theorems.hex_5d.hex_9a.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_diagonalSupported_iff
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0c.hex_d3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_params
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_cb.hex_ca.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_params
import Theorems.hex_4c.hex_e0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tr_params
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.bl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.br_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.mid_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.tl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.tr_params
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



set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hell2 : 1 < W.ell) (hb2 : 1 < W.b)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      (W.mid (by omega) (by omega)).fanRows
      (W.mid (by omega) (by omega)).fanCols := by
  apply ((W.mid (by omega) (by omega)).fanMinor_diagonalSupported_iff
    (by simp [mid]; omega) (by simp [mid]; omega)).mpr
  have htl := W.tl_diagonalSupported (by omega) hb2 hsupp
  have htlBounds := ((W.tl (by omega)).fanMinor_diagonalSupported_iff
    (by simp [tl]; omega) (by simp [tl]; omega)).mp htl
  have hlastEq :
      (W.mid (by omega) (by omega)).lastRight (by simp [mid]; omega) =
        (W.tl (by omega)).lastRight (by simp [tl]; omega) := by
    apply Fin.ext
    simp [mid, tl, lastRight]
  constructor
  · have htlLower := htlBounds.1
    unfold lower at htlLower ⊢
    simp only [q, tl, mid, lastRight] at htlLower ⊢
    change m + (D.beta
        ((W.mid (by omega) (by omega)).lastRight (by simp [mid]; omega)) : Nat) -
        ((W.ell - 1) + (W.b - 1)) ≤ W.rho + 1
    change m + (D.beta
        ((W.tl (by omega)).lastRight (by simp [tl]; omega)) : Nat) -
        (W.ell + (W.b - 1)) ≤ W.rho at htlLower
    rw [hlastEq]
    have hfloor := beta_succ_le (D := D)
      ((W.tl (by omega)).lastRight (by simp [tl]; omega))
    have hellLe := W.ell_le
    have hcb := W.cb_le
    omega
  · have hbr := W.br_diagonalSupported hell2 (by omega) hsupp
    have hbrBounds := ((W.br (by omega)).fanMinor_diagonalSupported_iff
      (by simp [br]; omega) (by simp [br]; omega)).mp hbr
    simpa [mid, br, upper, firstLeft] using hbrBounds.2
end ColomboGeneralK2.Odd.FanMinorWindow
