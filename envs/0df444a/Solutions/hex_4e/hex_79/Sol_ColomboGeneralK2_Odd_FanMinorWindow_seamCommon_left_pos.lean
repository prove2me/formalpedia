-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamCommon_left_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:26.607025+00:00
-- url     : https://prove2.me/submissions/50f506b7-6a93-495a-92cc-a93b5cede18e

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_3d.hex_03.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamCommon_eq_prod_Ico
import Theorems.hex_62.hex_7a.Thm_ColomboGeneralK2_Odd_FanMinorWindow_left_diagonal_supported_iff
import Theorems.hex_da.hex_98.Thm_ColomboGeneralK2_Odd_TwoFanData_openKnot_lt_z_of_lt_mergeOpenIndex


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D) (hq0 : 0 < W.q)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.fanRows W.fanCols) (t : Fin W.ell) :
    0 < W.seamCommon hq0
      (D.s ⟨m - W.ell + (t : Nat), by
        have := W.ell_le
        have := t.isLt
        omega⟩) := by
  let j : Fin m := ⟨m - W.ell + (t : Nat), by
    have := W.ell_le
    have := t.isLt
    omega⟩
  change 0 < W.seamCommon hq0 (D.s j)
  rw [W.seamCommon_eq_prod_Ico hq0]
  apply Finset.prod_pos
  intro h hh
  rw [sub_pos]
  unfold seamKnot
  have hdiag := (W.left_diagonal_supported_iff t).mp
    (hsupp (Fin.castAdd W.b t))
  have hh' := (Finset.mem_Ico.mp hh).2
  have hm := D.hm
  rw [dif_pos (by
    have hrows := W.rows_le
    omega)]
  change D.openKnot _ < D.z (D.alpha j)
  apply D.openKnot_lt_z_of_lt_mergeOpenIndex
  change W.rho + (h + 1) < m - 1 + (D.alpha j : Nat)
  change W.rho + (t : Nat) ≤ (D.alpha j : Nat) at hdiag
  omega
end ColomboGeneralK2.Odd.FanMinorWindow
