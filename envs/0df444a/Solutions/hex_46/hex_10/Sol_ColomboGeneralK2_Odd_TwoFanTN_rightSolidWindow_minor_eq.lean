-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanTN.rightSolidWindow_minor_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:35:38.708314+00:00
-- url     : https://prove2.me/submissions/5c350c4a-21e4-41e0-b71f-a720bbfffb69

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
import Theorems.hex_41.hex_71.Thm_ColomboGeneralK2_Odd_TwoFanTN_rightSolidWindow_cols

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)
namespace ColomboGeneralK2.Odd.TwoFanTN
theorem _root_.solution (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hright : m ≤ colStart)
    (hcol : colStart + k ≤ 2 * m) :
    (rightSolidWindow D k rowStart colStart hrow hright hcol).minor =
      matrixMinor (twoFanCoefficientMatrix D)
        (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol) := by
  unfold OneFanWindow.minor
  rw [rightSolidWindow_rows D k rowStart colStart hrow hright hcol,
    rightSolidWindow_cols D k rowStart colStart hrow hright hcol]
  rfl
end ColomboGeneralK2.Odd.TwoFanTN
