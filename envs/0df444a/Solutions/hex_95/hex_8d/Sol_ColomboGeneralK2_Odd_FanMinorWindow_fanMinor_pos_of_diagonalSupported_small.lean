-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_pos_of_diagonalSupported_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:34:03.249806+00:00
-- url     : https://prove2.me/submissions/9c12b132-835c-4910-b16d-fe1647b060a2

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_b5.hex_d0.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamKnot_slide
import Theorems.hex_e7.hex_54.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamBlockRotate_sign
import Theorems.hex_11.hex_4c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamEvalMatrix_det_pos
import Theorems.hex_0b.hex_06.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamPositiveScale_pos
import Theorems.hex_2a.hex_18.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamRawMatrix_rotated_eq_scaledEval
import Theorems.hex_cd.hex_4c.Thm_ColomboGeneralK2_Odd_FanMinorWindow_signed_prod_seamColumnScale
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
      W.fanRows W.fanCols) :
    0 < W.fanMinor := by
  have hq0 : 0 < W.q := by unfold q; omega
  let E := OddSlidingRootBasis.evalMatrix W.q W.seamA W.seamB W.seamPoints
  let M := W.seamRawMatrix
  let s : ℝ := ((Equiv.Perm.sign W.seamBlockRotate : ℤˣ) : ℝ)
  have hmatrix := W.seamRawMatrix_rotated_eq_scaledEval hell hb hq hsupp
  have hrot : (M.submatrix id W.seamBlockRotate).det =
      (∏ t : Fin W.q, W.seamColumnScale hq0 t) * E.det := by
    rw [hmatrix, Matrix.det_mul_row]
  have hperm : (M.submatrix id W.seamBlockRotate).det = s * M.det := by
    exact Matrix.det_permute' W.seamBlockRotate M
  have hsquare : s * s = 1 := by
    dsimp only [s]
    rw [W.seamBlockRotate_sign, ← pow_add]
    exact (Even.add_self ((W.q - 1) * W.ell)).neg_one_pow
  have hdet : M.det =
      (s * ∏ t : Fin W.q, W.seamColumnScale hq0 t) * E.det := by
    calc
      M.det = 1 * M.det := by ring
      _ = (s * s) * M.det := by rw [hsquare]
      _ = s * (s * M.det) := by ring
      _ = s * (M.submatrix id W.seamBlockRotate).det := by rw [hperm]
      _ = s * ((∏ t : Fin W.q, W.seamColumnScale hq0 t) * E.det) := by
        rw [hrot]
      _ = (s * ∏ t : Fin W.q, W.seamColumnScale hq0 t) * E.det := by ring
  have hscale : 0 < s * ∏ t : Fin W.q, W.seamColumnScale hq0 t := by
    rw [W.signed_prod_seamColumnScale hq0 hq]
    apply Finset.prod_pos
    intro t ht
    exact W.seamPositiveScale_pos hq0 hsupp t
  have heval : 0 < E.det := by
    exact W.seamEvalMatrix_det_pos hell hb hq hsupp
  unfold fanMinor
  change 0 < M.det
  rw [hdet]
  exact mul_pos hscale heval
end ColomboGeneralK2.Odd.FanMinorWindow
