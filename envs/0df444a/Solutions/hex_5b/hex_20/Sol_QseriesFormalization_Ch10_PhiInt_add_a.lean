-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.add_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:51:21.386144+00:00
-- url     : https://prove2.me/submissions/426c02f4-486c-4cd1-8c7b-d4c4d9b87a1a

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution (x y : PhiInt) : (x + y).a = x.a + y.a := rfl
end QseriesFormalization.Ch10.PhiInt
