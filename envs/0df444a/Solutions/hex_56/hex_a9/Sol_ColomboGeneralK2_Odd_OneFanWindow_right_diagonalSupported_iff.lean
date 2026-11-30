-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.right_diagonalSupported_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:24.4552+00:00
-- url     : https://prove2.me/submissions/bd9139b5-3b19-49d9-be8e-d8a2095234cd

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_08.hex_e7.Thm_ColomboGeneralK2_Odd_OneFanWindow_rows_val
import Theorems.hex_f1.hex_ef.Thm_ColomboGeneralK2_Odd_OneFanWindow_cols_right_eq
import Theorems.hex_1a.hex_ab.Thm_ColomboGeneralK2_Odd_OneFanWindow_firstLabel_val
import Theorems.hex_6d.hex_7b.Thm_ColomboGeneralK2_Odd_OneFanWindow_lastLabel_val
import Theorems.hex_a9.hex_77.Thm_ColomboGeneralK2_Odd_OneFanWindow_beta_block_growth
import Theorems.hex_3c.hex_c9.Thm_ColomboGeneralK2_Odd_FanMinorWindow_beta_block_growth
import Theorems.hex_a0.hex_15.Thm_ColomboGeneralK2_Odd_FanMinorWindow_beta_succ_le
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
    (hside : W.side = .right) (hq : 0 < W.q) :
    DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D) W.rows W.cols ↔
      m + (D.beta (W.lastLabel hq) : Nat) - W.q ≤ W.rho := by
  constructor
  · intro hsupp
    let t : Fin W.q := ⟨W.q - 1, by omega⟩
    have h := hsupp t
    rw [W.cols_right_eq hside t] at h
    have hrow : (W.rows t : Nat) = W.rho + W.q - 1 := by
      change W.rho + (W.q - 1) = W.rho + W.q - 1
      omega
    have hlabel :
        (⟨W.c + (t : Nat), by
          have := W.cq_le
          have := t.isLt
          omega⟩ : Fin m) = W.lastLabel hq := by
      apply Fin.ext
      dsimp [t]
      omega
    have h' : m - 1 + (D.beta (W.lastLabel hq) : Nat) ≤
        W.rho + W.q - 1 := by
      rw [hlabel] at h
      have hlow := h.1
      simp only [twoFanCoefficientMatrix_intervalSupport,
        TwoFanData.coefficientLo, Equiv.symm_apply_apply,
        Fin.le_iff_val_le_val] at hlow
      simpa [hrow] using hlow
    omega
  · intro hlast t
    rw [W.cols_right_eq hside]
    have hgrow := W.beta_block_growth hq t
    have hrow : (W.rows t : Nat) = W.rho + (t : Nat) := W.rows_val t
    simp only [twoFanCoefficientMatrix_intervalSupport, TwoFanData.coefficientLo,
      TwoFanData.coefficientHi, Equiv.symm_apply_apply, Fin.le_iff_val_le_val]
    constructor
    · change m - 1 +
          (D.beta ⟨W.c + (t : Nat), by
            have := W.cq_le
            have := t.isLt
            omega⟩ : Nat) ≤ W.rho + (t : Nat)
      have hlast' : m + (D.beta (W.lastLabel hq) : Nat) ≤ W.rho + W.q := by
        exact Nat.sub_le_iff_le_add.mp hlast
      have hqbound : W.q ≤ m + (D.beta (W.lastLabel hq) : Nat) := by
        have hbeta := FanMinorWindow.beta_succ_le (D := D) (W.lastLabel hq)
        have := W.cq_le
        omega
      omega
    · have := W.rows_le
      have := t.isLt
      omega
end ColomboGeneralK2.Odd.OneFanWindow
