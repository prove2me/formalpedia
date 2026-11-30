-- Prove2me | solution 1 for ColomboGeneralK2.Odd.OneFanWindow.leftPoints_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:31:59.764128+00:00
-- url     : https://prove2.me/submissions/4153155d-de09-4765-ab06-8fc76fbc39c8

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_6e.hex_fe.Def_ColomboGeneralK2_OddOneFanMinors
import Theorems.hex_31.hex_c2.Thm_ColomboGeneralK2_Odd_TwoFanData_s_strictMono


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.OneFanWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.OneFanWindow
theorem _root_.solution (W : OneFanWindow D) : StrictMono W.leftPoints := by
  intro x y hxy
  unfold leftPoints
  apply D.s_strictMono
  change W.c + (x : Nat) < W.c + (y : Nat)
  exact Nat.add_lt_add_left hxy _
end ColomboGeneralK2.Odd.OneFanWindow
