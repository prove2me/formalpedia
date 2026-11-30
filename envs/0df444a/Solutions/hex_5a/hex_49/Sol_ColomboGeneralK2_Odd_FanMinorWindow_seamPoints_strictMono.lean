-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamPoints_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:37.952484+00:00
-- url     : https://prove2.me/submissions/764e742d-2402-4427-a5f1-c0381ddafbac

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_37.hex_c3.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_rank_lt_firstLeft_rank
import Theorems.hex_e6.hex_51.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanRows_val
import Theorems.hex_40.hex_c7.Thm_ColomboGeneralK2_Odd_FanMinorWindow_firstLeft_val
import Theorems.hex_5a.hex_36.Thm_ColomboGeneralK2_Odd_FanMinorWindow_lastRight_val
import Theorems.hex_0b.hex_cc.Thm_ColomboGeneralK2_Odd_FanMinorWindow_q_eq
import Theorems.hex_5f.hex_bd.Thm_ColomboGeneralK2_Odd_TwoFanData_mergeOpenIndex_val
import Theorems.hex_26.hex_e0.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_mergeOpenIndex
import Theorems.hex_31.hex_c2.Thm_ColomboGeneralK2_Odd_TwoFanData_s_strictMono
import Theorems.hex_f9.hex_ad.Thm_ColomboGeneralK2_Odd_TwoFanData_u_strictMono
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
    (hell : 0 < W.ell) (hb : 0 < W.b) (hq : W.q ≤ m - 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) : StrictMono W.seamPoints := by
  intro x y hxy
  unfold seamPoints
  by_cases hx : (x : Nat) < W.b
  · by_cases hy : (y : Nat) < W.b
    · simp only [dif_pos hx, dif_pos hy]
      apply D.u_strictMono
      change W.c + (x : Nat) < W.c + (y : Nat)
      exact Nat.add_lt_add_left hxy _
    · simp only [dif_pos hx, dif_neg hy]
      change D.z (D.beta ⟨W.c + (x : Nat), _⟩) <
        D.z (D.alpha ⟨m - W.ell + ((y : Nat) - W.b), _⟩)
      apply D.z_strict
      have hlast := W.lastRight_rank_lt_firstLeft_rank hell hb hq hsupp
      have hright :
          (D.beta ⟨W.c + (x : Nat), by
            have := W.cb_le
            have := x.isLt
            omega⟩ : Nat) ≤ (D.beta (W.lastRight hb) : Nat) := by
        apply D.beta_strictMono.monotone
        change W.c + (x : Nat) ≤ W.c + W.b - 1
        have := x.isLt
        omega
      have hleft : (D.alpha (W.firstLeft hell) : Nat) ≤
          (D.alpha ⟨m - W.ell + ((y : Nat) - W.b), by
            have := W.ell_le
            have hy' := y.isLt
            have hyb : W.b ≤ (y : Nat) := Nat.le_of_not_gt hy
            change (y : Nat) < W.ell + W.b at hy'
            omega⟩ : Nat) := by
        apply D.alpha_strictMono.monotone
        change m - W.ell ≤ m - W.ell + ((y : Nat) - W.b)
        omega
      exact lt_of_le_of_lt hright (lt_of_lt_of_le hlast hleft)
  · have hy : ¬ (y : Nat) < W.b := by
      intro hy
      exact hx (lt_trans hxy hy)
    simp only [dif_neg hx, dif_neg hy]
    apply D.s_strictMono
    change m - W.ell + ((x : Nat) - W.b) <
      m - W.ell + ((y : Nat) - W.b)
    have hxb : W.b ≤ (x : Nat) := Nat.le_of_not_gt hx
    exact Nat.add_lt_add_left (Nat.sub_lt_sub_right hxb hxy) _
end ColomboGeneralK2.Odd.FanMinorWindow
