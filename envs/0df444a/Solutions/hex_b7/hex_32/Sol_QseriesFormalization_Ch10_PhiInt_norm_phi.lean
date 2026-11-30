-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.norm_phi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:19:46.59198+00:00
-- url     : https://prove2.me/submissions/9e743529-c0d6-4af6-b882-31367e3122ac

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
namespace QseriesFormalization.Ch10
namespace PhiInt
theorem _root_.solution : PhiInt.norm PhiInt.phi = -1 := by
  rfl
end PhiInt
end QseriesFormalization.Ch10
