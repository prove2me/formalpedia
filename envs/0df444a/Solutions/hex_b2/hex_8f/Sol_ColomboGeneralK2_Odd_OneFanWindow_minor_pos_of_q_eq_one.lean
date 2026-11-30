-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.minor_pos_of_q_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:47:56.860237+00:00
-- url     : https://prove2.me/submissions/ecb5662f-115a-46e6-8be9-c16d5eb54eda

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_52.hex_b2.Thm_ColomboGeneralK2_Odd_DiagonalSupported_entry_pos


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D) (hq : W.q = 1)
    (hsupp : DiagonalSupported (twoFanCoefficientMatrix_intervalSupport D)
      W.rows W.cols) : 0 < W.minor := by
  obtain ⟨side, c, q, rho, hcq, hrows⟩ := W
  change q = 1 at hq
  subst q
  rw [minor, matrixMinor_one]
  exact hsupp.entry_pos 0
end ColomboGeneralK2.Odd.OneFanWindow
