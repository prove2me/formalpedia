-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.mk_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:57:44.051194+00:00
-- url     : https://prove2.me/submissions/508bb3cb-b961-4db4-848a-eaaa8a64b78f

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution (a b : Int) : (PhiInt.mk a b).b = b := rfl
end QseriesFormalization.Ch10.PhiInt
