-- Prove2me | solution 2 for QseriesFormalization.Ch10.toF4_eps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T00:07:15.580525+00:00
-- url     : https://prove2.me/submissions/ed0f341e-9588-4aaf-8a37-8f161851ff1b

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
theorem solution : toF4 PhiInt.eps = (1, 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
