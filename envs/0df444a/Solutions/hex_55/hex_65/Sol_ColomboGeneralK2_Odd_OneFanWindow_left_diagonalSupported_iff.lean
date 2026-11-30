-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.left_diagonalSupported_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:41.041059+00:00
-- url     : https://prove2.me/submissions/0bea55cf-bf27-4ff3-9337-8f150d1661a6

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_0e.hex_5a.Thm_ColomboGeneralK2_Odd_OneFanWindow_cols_left_eq
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_37.hex_87.Thm_ColomboGeneralK2_Odd_OneFanWindow_alpha_block_growth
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

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D)
    (hside : W.side = .left) (hq : 0 < W.q) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D) W.rows W.cols ↔
      W.rho ≤ (D.alpha (W.firstLabel hq) : Nat) := by
  constructor
  · intro hsupp
    have h := hsupp ⟨0, hq⟩
    rw [W.cols_left_eq hside] at h
    have hrow : (W.rows ⟨0, hq⟩ : Nat) = W.rho := by simp [rows_val]
    simpa [twoFanCoefficientMatrix_intervalSupport, TwoFanData.coefficientLo,
      TwoFanData.coefficientHi, firstLabel, hrow, Fin.le_def] using h.2
  · intro hfirst t
    rw [W.cols_left_eq hside]
    have hgrow := W.alpha_block_growth hq t
    have hrow : (W.rows t : Nat) = W.rho + (t : Nat) := W.rows_val t
    simp only [twoFanCoefficientMatrix_intervalSupport, TwoFanData.coefficientLo,
      TwoFanData.coefficientHi, Equiv.symm_apply_apply, Fin.le_iff_val_le_val]
    constructor
    · omega
    · change W.rho + (t : Nat) ≤
        (D.alpha ⟨W.c + (t : Nat), by
          have := W.cq_le
          have := t.isLt
          omega⟩ : Nat)
      simpa [firstLabel] using le_trans (Nat.add_le_add_right hfirst (t : Nat)) hgrow
end ColomboGeneralK2.Odd.OneFanWindow
