-- Prove2me | solution 1 for ColomboGeneralK2.Odd.twoFan_supportedSolidMinor_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:17.00269+00:00
-- url     : https://prove2.me/submissions/805616ad-613e-4261-977a-178798454084

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
import Theorems.hex_2b.hex_08.Thm_ColomboGeneralK2_Odd_TwoFanTN_leftSolidWindow_diagonalSupported
import Theorems.hex_0b.hex_c6.Thm_ColomboGeneralK2_Odd_TwoFanTN_rightSolidWindow_diagonalSupported
import Theorems.hex_d7.hex_2b.Thm_ColomboGeneralK2_Odd_TwoFanTN_seamSolidWindow_diagonalSupported
import Theorems.hex_6f.hex_3d.Thm_ColomboGeneralK2_Odd_TwoFanTN_leftSolidWindow_minor_eq
import Theorems.hex_46.hex_10.Thm_ColomboGeneralK2_Odd_TwoFanTN_rightSolidWindow_minor_eq
import Theorems.hex_d0.hex_a5.Thm_ColomboGeneralK2_Odd_TwoFanTN_seamSolidWindow_minor_eq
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
import Theorems.hex_9f.hex_d1.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_pos_of_diagonalSupported_large
import Theorems.hex_95.hex_8d.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_pos_of_diagonalSupported_small
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_91.hex_cd.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_q
import Theorems.hex_7c.hex_1b.Thm_ColomboGeneralK2_Odd_FanMinorWindow_leftOneFan_side
import Theorems.hex_0c.hex_d3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_mid_params
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_60.hex_30.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_q
import Theorems.hex_6a.hex_91.Thm_ColomboGeneralK2_Odd_FanMinorWindow_rightOneFan_side
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_cb.hex_ca.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tl_params
import Theorems.hex_4c.hex_e0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_tr_params
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_66.hex_0f.Thm_ColomboGeneralK2_Odd_OneFanWindow_minor_pos_of_diagonalSupported
import Theorems.hex_58.hex_52.Thm_ColomboGeneralK2_Odd_OneFanWindow_rootAt_eq_openKnot
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_68.hex_42.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_gapSlot
import Theorems.hex_f5.hex_98.Thm_ColomboGeneralK2_Odd_insertGapOrderEmb_apply_succAbove
import Theorems.hex_ca.hex_d9.Thm_ColomboGeneralK2_Odd_prefixOrderEmb_apply
import Theorems.hex_9c.hex_12.Thm_ColomboGeneralK2_Odd_suffixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.bl_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.br_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.fanRows_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.firstLeft_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.lastRight_val
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_q
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.leftOneFan_side
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.mid_params
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.q_eq
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_q
attribute [local simp] ColomboGeneralK2.Odd.FanMinorWindow.rightOneFan_side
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
attribute [local simp] ColomboGeneralK2.Odd.prefixOrderEmb_apply
attribute [local simp] ColomboGeneralK2.Odd.suffixOrderEmb_apply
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
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) :
    SupportedSolidMinorsPositive (twoFanCoefficientMatrix_intervalSupport D) := by
  intro k rowStart colStart hrow hcol hsupp
  by_cases hleft : colStart + k ≤ m
  · let W := TwoFanTN.leftSolidWindow D k rowStart colStart hrow hleft
    have hsuppW : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
        W.rows W.cols := by
      dsimp only [W]
      exact TwoFanTN.leftSolidWindow_diagonalSupported D k rowStart colStart
        hrow hleft hcol hsupp
    have hpos : 0 < W.minor := W.minor_pos_of_diagonalSupported hsuppW
    have hminor : W.minor = matrixMinor (twoFanCoefficientMatrix D)
        (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol) := by
      dsimp only [W]
      exact TwoFanTN.leftSolidWindow_minor_eq D k rowStart colStart hrow hleft hcol
    rw [hminor] at hpos
    exact hpos
  · by_cases hright : m ≤ colStart
    · let W := TwoFanTN.rightSolidWindow D k rowStart colStart hrow hright hcol
      have hsuppW : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
          W.rows W.cols := by
        dsimp only [W]
        exact TwoFanTN.rightSolidWindow_diagonalSupported D k rowStart colStart
          hrow hright hcol hsupp
      have hpos : 0 < W.minor := W.minor_pos_of_diagonalSupported hsuppW
      have hminor : W.minor = matrixMinor (twoFanCoefficientMatrix D)
          (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol) := by
        dsimp only [W]
        exact TwoFanTN.rightSolidWindow_minor_eq D k rowStart colStart hrow hright hcol
      rw [hminor] at hpos
      exact hpos
    · have hstart : colStart < m := lt_of_not_ge hright
      have hcross : m < colStart + k := lt_of_not_ge hleft
      let W := TwoFanTN.seamSolidWindow D k rowStart colStart hrow hstart hcross hcol
      have hell : 0 < W.ell := by
        dsimp only [W, TwoFanTN.seamSolidWindow]
        omega
      have hb : 0 < W.b := by
        dsimp only [W, TwoFanTN.seamSolidWindow]
        omega
      have hq : W.q = k := by
        dsimp only [W]
        exact TwoFanTN.seamSolidWindow_q D k rowStart colStart hrow hstart hcross hcol
      have hsuppW : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
          W.fanRows W.fanCols := by
        dsimp only [W]
        exact TwoFanTN.seamSolidWindow_diagonalSupported D k rowStart colStart
          hrow hstart hcross hcol hsupp
      have hpos : 0 < W.fanMinor := by
        by_cases hsmall : k ≤ m - 1
        · have hsmallW : W.q ≤ m - 1 := by rw [hq]; exact hsmall
          exact W.fanMinor_pos_of_diagonalSupported_small hell hb hsmallW hsuppW
        · have hlargeW : m ≤ W.q := by
            rw [hq]
            omega
          exact W.fanMinor_pos_of_diagonalSupported_large hell hb hlargeW hsuppW
      have hminor : W.fanMinor = matrixMinor (twoFanCoefficientMatrix D)
          (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol) := by
        dsimp only [W]
        exact TwoFanTN.seamSolidWindow_minor_eq D k rowStart colStart
          hrow hstart hcross hcol
      rw [hminor] at hpos
      exact hpos
end ColomboGeneralK2.Odd
