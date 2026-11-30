-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.minor_eq_zero_of_not_diagonalSupported
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:27:19.535173+00:00
-- url     : https://prove2.me/submissions/e55b3605-2adb-4e95-b5f0-e3fd0174462d

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_a2.hex_69.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_zero_of_not_diagonalSupported


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D)
    (h : ¬ DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D) W.rows W.cols) :
    W.minor = 0 := by
  unfold minor
  exact matrixMinor_eq_zero_of_not_diagonalSupported
    (twoFanCoefficientMatrix_intervalSupport D) W.rows W.cols h
end ColomboGeneralK2.Odd.OneFanWindow
