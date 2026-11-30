-- Prove2me | solution 1 for ColomboGeneralK2.Odd.twoFanCoefficientMatrix_tn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:40:49.480556+00:00
-- url     : https://prove2.me/submissions/0de4386b-d0bf-492e-ac88-519907d44167

import Definitions.hex_ae.hex_95.Def_ColomboGeneralK2_OddTwoFanLargeSeam
import Definitions.hex_4d.hex_0f.Def_ColomboGeneralK2_OddStaircasePromotion
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f8.hex_4e.Def_ColomboGeneralK2_OddTwoFanTN
import Theorems.hex_9b.hex_64.Thm_ColomboGeneralK2_Odd_twoFan_supportedSolidMinor_pos
import Theorems.hex_f5.hex_d6.Thm_ColomboGeneralK2_Odd_isTotallyNonnegative_of_supportedSolidMinorsPositive


set_option autoImplicit true
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {m : Nat} (D : TwoFanData m) :
    IsTotallyNonnegative (twoFanCoefficientMatrix D) :=
  isTotallyNonnegative_of_supportedSolidMinorsPositive
    (twoFanCoefficientMatrix_intervalSupport D) (twoFan_supportedSolidMinor_pos D)
end ColomboGeneralK2.Odd
