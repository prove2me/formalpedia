-- Prove2me | solution 1 for QseriesFormalization.Ch10.toF4_eps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:49:01.890226+00:00
-- url     : https://prove2.me/submissions/aed801fc-d1e9-40be-8cfb-145d87b4188d

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution : toF4 PhiInt.eps = (1, 1) := rfl
end QseriesFormalization.Ch10
