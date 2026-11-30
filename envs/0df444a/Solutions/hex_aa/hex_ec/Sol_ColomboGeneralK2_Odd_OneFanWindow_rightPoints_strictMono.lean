-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.rightPoints_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:32:00.279649+00:00
-- url     : https://prove2.me/submissions/ca8edcf4-d0c9-45a1-9d27-6092a90be094

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_f9.hex_ad.Thm_ColomboGeneralK2_Odd_TwoFanData_u_strictMono


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D) : StrictMono W.rightPoints := by
  intro x y hxy
  unfold rightPoints
  apply D.u_strictMono
  change W.c + (x : Nat) < W.c + (y : Nat)
  exact Nat.add_lt_add_left hxy _
end ColomboGeneralK2.Odd.OneFanWindow
