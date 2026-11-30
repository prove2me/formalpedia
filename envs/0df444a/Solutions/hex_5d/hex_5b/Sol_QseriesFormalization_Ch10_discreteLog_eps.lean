-- Prove2me | solution 1 for QseriesFormalization.Ch10.discreteLog_eps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:47:12.44218+00:00
-- url     : https://prove2.me/submissions/1bd2b910-7f83-44e0-bec1-bd4228515c1e

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
import Theorems.hex_9d.hex_72.Thm_QseriesFormalization_Ch10_toF4_eps

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution : discreteLog (toF4 PhiInt.eps) = 1 := by
  rw [toF4_eps]; decide
end QseriesFormalization.Ch10
