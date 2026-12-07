-- Prove2me | solution 2 for QseriesFormalization.Ch10.discreteLog_eps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:11:07.563128+00:00
-- url     : https://prove2.me/submissions/8825f1e3-94fe-47a2-8bff-dc4a7d17faad

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
theorem solution : discreteLog (toF4 PhiInt.eps) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
