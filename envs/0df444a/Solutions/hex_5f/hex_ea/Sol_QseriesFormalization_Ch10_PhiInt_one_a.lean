-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.one_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:51:17.933476+00:00
-- url     : https://prove2.me/submissions/28caa946-f4a4-4543-9a62-a768c3e55c9b

import Mathlib.Tactic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Ring.Int.Parity
import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
open QseriesFormalization.Ch10.PhiInt
namespace QseriesFormalization.Ch10.PhiInt
theorem _root_.solution : (1 : PhiInt).a = 1 := rfl
end QseriesFormalization.Ch10.PhiInt
