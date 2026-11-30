-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_pos_of_diagonalSupported_large
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:38:27.813182+00:00
-- url     : https://prove2.me/submissions/b4c98bdc-ab23-46b8-badd-db5bc177696a

import Definitions.hex_ad.hex_17.Def_ColomboGeneralK2_OddTwoFanCondensationSupport
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Theorems.hex_7c.hex_1b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_side
import Theorems.hex_6a.hex_91.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_side
import Theorems.hex_91.hex_cd.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_q
import Theorems.hex_60.hex_30.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_q
import Theorems.hex_33.hex_b2.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_eq_leftOneFan_minor_of_b_eq_zero
import Theorems.hex_44.hex_92.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_eq_rightOneFan_minor_of_ell_eq_zero
import Theorems.hex_7e.hex_29.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_diagonalSupported_general
import Theorems.hex_1b.hex_5e.Thm_ColomboGeneralK2_Odd_FanMinorWindow_br_diagonalSupported_general
import Theorems.hex_c6.hex_a2.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_diagonalSupported_general
import Theorems.hex_7f.hex_9f.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tr_fanMinor_eq_zero_of_rho_eq_lower_general
import Theorems.hex_16.hex_d3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_bl_fanMinor_eq_zero_of_rho_eq_upper_general
import Theorems.hex_66.hex_0f.Thm_ColomboGeneralK2_Odd_OneFanWindow_minor_pos_of_diagonalSupported
import Theorems.hex_49.hex_e4.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_diagonalSupported
import Theorems.hex_6a.hex_f3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_diagonalSupported_of_ell_eq_zero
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
import Theorems.hex_c3.hex_21.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_desnanotJacobi
import Theorems.hex_5d.hex_9a.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_diagonalSupported_iff
import Theorems.hex_95.hex_8d.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_pos_of_diagonalSupported_small
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_b8.hex_b1.Thm_ColomboGeneralK2_Odd_FanMinorWindow_large_seam_width_one
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0c.hex_d3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_params
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_cb.hex_ca.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_params
import Theorems.hex_4c.hex_e0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tr_params
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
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
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : m ≤ W.q)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) : 0 < W.fanMinor := by
  let P : Nat → Prop := fun q ↦
    ∀ N : FanMinorWindow D, N.q = q → 0 < N.ell → 0 < N.b →
      m ≤ N.q →
      DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
        N.fanRows N.fanCols →
      0 < N.fanMinor
  have hP : ∀ q, P q := by
    intro q
    induction q using Nat.strong_induction_on with
    | h q ih =>
        intro N hNq hellN hbN hlargeN hsuppN
        have neighbor_pos : ∀ (K : FanMinorWindow D), K.q < q →
            DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
              K.fanRows K.fanCols →
            0 < K.fanMinor := by
          intro K hKq hsuppK
          by_cases hell0 : K.ell = 0
          · rw [K.fanMinor_eq_rightOneFan_minor_of_ell_eq_zero hell0]
            apply K.rightOneFan.minor_pos_of_diagonalSupported
            exact K.rightOneFan_diagonalSupported_of_ell_eq_zero hell0 hsuppK
          · by_cases hb0 : K.b = 0
            · rw [K.fanMinor_eq_leftOneFan_minor_of_b_eq_zero hb0]
              apply K.leftOneFan.minor_pos_of_diagonalSupported
              exact K.leftOneFan_diagonalSupported hsuppK
            · have hellK : 0 < K.ell := Nat.pos_of_ne_zero hell0
              have hbK : 0 < K.b := Nat.pos_of_ne_zero hb0
              by_cases hsmallK : K.q ≤ m - 1
              · exact K.fanMinor_pos_of_diagonalSupported_small
                  hellK hbK hsmallK hsuppK
              · have hlargeK : m ≤ K.q := by omega
                exact ih K.q hKq K rfl hellK hbK hlargeK hsuppK
        have htlq : (N.tl hbN).q < q := by
          rw [← hNq]
          dsimp only [FanMinorWindow.q, tl]
          omega
        have hbrq : (N.br hellN).q < q := by
          rw [← hNq]
          dsimp only [FanMinorWindow.q, br]
          omega
        have hmidq : (N.mid hellN hbN).q < q := by
          rw [← hNq]
          dsimp only [FanMinorWindow.q, mid]
          omega
        have htl : 0 < (N.tl hbN).fanMinor :=
          neighbor_pos (N.tl hbN) htlq
            (N.tl_diagonalSupported_general hbN hsuppN)
        have hbr : 0 < (N.br hellN).fanMinor :=
          neighbor_pos (N.br hellN) hbrq
            (N.br_diagonalSupported_general hellN hsuppN)
        have hmid : 0 < (N.mid hellN hbN).fanMinor :=
          neighbor_pos (N.mid hellN hbN) hmidq
            (N.mid_diagonalSupported_general hellN hbN hsuppN)
        have hbds := (N.fanMinor_diagonalSupported_iff hellN hbN).mp hsuppN
        have hwidth := N.large_seam_width_one hellN hbN hlargeN
        have hend : N.rho = N.lower hbN ∨ N.rho = N.upper hellN := by
          omega
        have hDJ := N.fanMinor_desnanotJacobi hellN hbN
        rcases hend with hlower | hupper
        · have htr := N.tr_fanMinor_eq_zero_of_rho_eq_lower_general
              hellN hbN hlower
          rw [htr, zero_mul, sub_zero] at hDJ
          have hprod : 0 < N.fanMinor * (N.mid hellN hbN).fanMinor := by
            rw [hDJ]
            exact mul_pos htl hbr
          exact pos_of_mul_pos_left hprod (le_of_lt hmid)
        · have hbl := N.bl_fanMinor_eq_zero_of_rho_eq_upper_general
              hellN hbN hupper
          rw [hbl, mul_zero, sub_zero] at hDJ
          have hprod : 0 < N.fanMinor * (N.mid hellN hbN).fanMinor := by
            rw [hDJ]
            exact mul_pos htl hbr
          exact pos_of_mul_pos_left hprod (le_of_lt hmid)
  exact hP W.q W rfl hell hb hq hsupp
end ColomboGeneralK2.Odd.FanMinorWindow
