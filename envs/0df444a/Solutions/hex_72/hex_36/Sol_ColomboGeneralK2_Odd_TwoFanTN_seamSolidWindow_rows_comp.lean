-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanTN.seamSolidWindow_rows_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:54:23.48226+00:00
-- url     : https://prove2.me/submissions/584934b3-940f-4bf9-a2b4-71daf5ae08b5

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN

set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)
namespace ColomboGeneralK2.Odd.TwoFanTN
theorem _root_.solution (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart < m)
    (hcross : m < colStart + k) (hcol : colStart + k ≤ 2 * m) :
    (seamSolidWindow D k rowStart colStart hrow hleft hcross hcol).fanRows =
      (seamSolidOrderIso D k rowStart colStart hrow hleft hcross hcol).toOrderEmbedding.comp
        (intervalOrderEmb rowStart hrow) := by
  let W := seamSolidWindow D k rowStart colStart hrow hleft hcross hcol
  let e := seamSolidOrderIso D k rowStart colStart hrow hleft hcross hcol
  ext t
  change W.rho + (t : Nat) = rowStart + (e t : Nat)
  have he : (e t : Nat) = (t : Nat) := by
    change ((Fin.castOrderIso
      (seamSolidWindow_q D k rowStart colStart hrow hleft hcross hcol)) t : Nat) =
        (t : Nat)
    rw [Fin.castOrderIso_apply]
    exact Fin.val_cast _ _
  change rowStart + (t : Nat) = rowStart + (e t : Nat)
  omega
end ColomboGeneralK2.Odd.TwoFanTN
