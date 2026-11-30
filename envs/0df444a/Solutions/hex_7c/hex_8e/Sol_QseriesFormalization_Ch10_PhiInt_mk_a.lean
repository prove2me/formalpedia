-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.mk_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:57:43.427113+00:00
-- url     : https://prove2.me/submissions/a3b2fbcd-09b3-42eb-9467-699fa86c39d8

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution (a b : Int) : (PhiInt.mk a b).a = a := rfl
end QseriesFormalization.Ch10.PhiInt
