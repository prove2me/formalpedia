-- Prove2me | solution 1 for QseriesFormalization.Ch10.PhiInt.intCast_b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:29:19.892134+00:00
-- url     : https://prove2.me/submissions/50493e8c-ff64-4276-8fac-a8b53489788a

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
namespace PhiInt
theorem _root_.solution (n : Int) : ((n : PhiInt).b) = 0 := rfl
end PhiInt
end QseriesFormalization.Ch10
