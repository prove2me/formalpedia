-- Prove2me | solution 1 for QseriesFormalization.Ch10.epsUnit_val
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:38:49.744038+00:00
-- url     : https://prove2.me/submissions/d678f814-211c-40b9-bfc8-666462f6b66c

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution : (epsUnit : PhiInt) = PhiInt.eps := rfl
end QseriesFormalization.Ch10
