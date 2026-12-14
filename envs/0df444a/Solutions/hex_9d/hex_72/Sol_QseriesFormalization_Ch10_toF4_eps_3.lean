-- Prove2me | solution 3 for QseriesFormalization.Ch10.toF4_eps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:55:49.898818+00:00
-- url     : https://prove2.me/submissions/784b2b12-f5cc-4f33-b657-74d0504f351a

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Mathlib.Data.ZMod.Basic
import Definitions.hex_cc.hex_fa.Def_QseriesFormalization_Ch10_F4
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 120000
theorem solution : toF4 PhiInt.eps = (1, 1) := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
