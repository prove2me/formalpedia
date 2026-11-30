-- Prove2me | solution 1 for ColomboGeneralK2.Odd.FanMinorWindow.seamCommon_eq_rootInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:30:40.567803+00:00
-- url     : https://prove2.me/submissions/f5e544be-155a-44e5-90f9-cab8abb5d673

import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_be.hex_33.Def_ColomboGeneralK2_OddTwoFanWindows
import Definitions.hex_b9.hex_e3.Def_ColomboGeneralK2_OddSlidingRootBasis
import Definitions.hex_4f.hex_eb.Def_ColomboGeneralK2_OddTwoFanSmallSeam
import Theorems.hex_3d.hex_03.Thm_ColomboGeneralK2_Odd_FanMinorWindow_seamCommon_eq_prod_Ico

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.FanMinorWindow
variable {m : Nat} {D : TwoFanData m}
namespace ColomboGeneralK2.Odd.FanMinorWindow
theorem _root_.solution (W : FanMinorWindow D) (hq : 0 < W.q)
    (y : ℝ) :
    W.seamCommon hq y =
      ∏ k ∈ Ico W.q (m - 1), (y - W.seamKnot k) := by
  rw [W.seamCommon_eq_prod_Ico hq]
  rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range]
  have hm := D.hm
  have hq' : W.q - 1 + 1 = W.q := by omega
  have hcount : (m - 2) - (W.q - 1) = (m - 1) - W.q := by omega
  rw [hcount]
  apply Finset.prod_congr rfl
  intro k hk
  congr 2
  omega
end ColomboGeneralK2.Odd.FanMinorWindow
