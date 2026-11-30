-- Prove2me | solution 1 for QseriesFormalization.Ch10.lambdaOf_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:01:04.012144+00:00
-- url     : https://prove2.me/submissions/bb18654a-9c07-412b-ab83-8f16dc3ac7bb

import Definitions.hex_ce.hex_0f.Def_QseriesFormalization_Ch10_ShintaniSector
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Definitions.hex_79.hex_8a.Def_QseriesFormalization_Ch10_IotaInvariant
import Theorems.hex_f9.hex_62.Thm_QseriesFormalization_Ch10_toF4_neg

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution (x : PhiInt) : lambdaOf (-x) = lambdaOf x := by
  unfold lambdaOf
  rw [toF4_neg]
end QseriesFormalization.Ch10
