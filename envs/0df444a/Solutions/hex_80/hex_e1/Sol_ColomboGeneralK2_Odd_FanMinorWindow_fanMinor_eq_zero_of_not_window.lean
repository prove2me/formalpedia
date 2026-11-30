-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.fanMinor_eq_zero_of_not_window
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:30.578425+00:00
-- url     : https://prove2.me/submissions/e870e1f0-be09-461d-8d4a-bb64399f23a0

import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_13.hex_a8.Def_ColomboGeneralK2_OddDesnanotJacobi
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Theorems.hex_5d.hex_9a.Thm_ColomboGeneralK2_Odd_FanMinorWindow_fanMinor_diagonalSupported_iff
import Theorems.hex_a2.hex_69.Thm_ColomboGeneralK2_Odd_matrixMinor_eq_zero_of_not_diagonalSupported


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D)
    (hell : 0 < W.ell) (hb : 0 < W.b)
    (hout : ¬ (W.lower hb ≤ W.rho ∧ W.rho ≤ W.upper hell)) :
    W.fanMinor = 0 := by
  unfold fanMinor
  apply matrixMinor_eq_zero_of_not_diagonalSupported
    (twoFanCoefficientMatrix_intervalSupport D) W.fanRows W.fanCols
  rwa [W.fanMinor_diagonalSupported_iff hell hb]
end ColomboGeneralK2.Odd.FanMinorWindow
