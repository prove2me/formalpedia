-- Prove2me | solution 2 for QseriesFormalization.Ch10.PhiInt.norm_phi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:56:01.253581+00:00
-- url     : https://prove2.me/submissions/19d342c7-aca8-4908-b109-e252c8a46782

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
set_option maxHeartbeats 120000
theorem solution : PhiInt.norm PhiInt.phi = -1 := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
