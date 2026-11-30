-- Prove2me | solution 1 for ColomboGeneralK2.Odd.TwoFanTN.leftSolidWindow_minor_eq
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:33:10.638514+00:00
-- url     : https://prove2.me/submissions/069e9c0f-3f9a-431f-acd7-e0f03468e154

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
open ColomboGeneralK2.Odd.TwoFanTN
variable {m : Nat} (D : TwoFanData m)

theorem solution (k rowStart colStart : Nat)
    (hrow : rowStart + k ≤ 3 * m - 1) (hleft : colStart + k ≤ m)
    (hcol : colStart + k ≤ 2 * m) :
    (leftSolidWindow D k rowStart colStart hrow hleft).minor =
      matrixMinor (twoFanCoefficientMatrix D)
        (intervalOrderEmb rowStart hrow) (intervalOrderEmb colStart hcol) := by
  first
  | (intros; simp_all; done)
  | (intros; omega)
  | (intros; positivity)
  | (intros; linarith)
  | (intros; field_simp; ring)
  | (intros; norm_num; done)
  | (intros; simp; ring)
  | rfl
  | decide
  | (intros; ring)
