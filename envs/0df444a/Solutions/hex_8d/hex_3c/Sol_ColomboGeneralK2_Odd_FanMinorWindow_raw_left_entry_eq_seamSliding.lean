-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.raw_left_entry_eq_seamSliding
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:46.902572+00:00
-- url     : https://prove2.me/submissions/25e2da87-8d6b-4385-acbb-c3a672fa3a6f

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_8a.hex_52.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanCols_left_eq
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_62.hex_7a.Thm_ColomboGeneralK2_Odd_FanMinorWindow_left_diagonal_supported_iff
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_dd.hex_34.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_alpha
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
theorem _root_.solution (W : FanMinorWindow D)
    (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) (v : Fin W.q) (t : Fin W.ell) :
    twoFanCoefficientMatrix D (W.fanRows v) (W.fanCols (Fin.castAdd W.b t)) =
      W.seamSliding v
        (D.s ⟨m - W.ell + (t : Nat), by
          have := W.ell_le
          have := t.isLt
          omega⟩) := by
  rw [W.fanCols_left_eq t, twoFanCoefficientMatrix_left_apply]
  let j : Fin m := ⟨m - W.ell + (t : Nat), by
    have := W.ell_le
    have := t.isLt
    omega⟩
  change D.leftCoefficient (W.fanRows v) j = W.seamSliding v (D.s j)
  unfold TwoFanData.leftCoefficient
  by_cases hmask : (W.fanRows v : Nat) ≤ (D.alpha j : Nat)
  · rw [if_pos hmask]
    rfl
  · rw [if_neg hmask]
    symm
    unfold seamSliding
    have hdiag := (W.left_diagonal_supported_iff t).mp
      (hsupp (Fin.castAdd W.b t))
    have hv := v.isLt
    have ht := t.isLt
    have hm := D.hm
    have hq' : W.ell + W.b ≤ m - 1 := by simpa [q] using hq
    have hmask' : (D.alpha j : Nat) < W.rho + (v : Nat) := by
      change (D.alpha j : Nat) < (W.fanRows v : Nat)
      exact Nat.lt_of_not_ge hmask
    have hstart : W.rho + (v : Nat) + 1 ≤
        m - 1 + (D.alpha j : Nat) := by
      change (v : Nat) < W.ell + W.b at hv
      change W.rho + (t : Nat) ≤ (D.alpha j : Nat) at hdiag
      omega
    have hend : m - 1 + (D.alpha j : Nat) <
        W.rho + (v : Nat) + 1 + (m - 2) := by omega
    let hroot : Fin (m - 2) :=
      ⟨m - 1 + (D.alpha j : Nat) - (W.rho + (v : Nat) + 1), by omega⟩
    apply Finset.prod_eq_zero (Finset.mem_univ hroot)
    apply sub_eq_zero.mpr
    rw [← D.openKnot_alpha j]
    congr 1
    apply Fin.ext
    dsimp only [TwoFanData.slideIndex, TwoFanData.mergeOpenIndex, hroot]
    change m - 1 + (D.alpha j : Nat) = W.rho + (v : Nat) +
      (m - 1 + (D.alpha j : Nat) - (W.rho + (v : Nat) + 1)) + 1
    omega
end ColomboGeneralK2.Odd.FanMinorWindow
