-- Prove2me | solution 1 for QseriesFormalization.Ch10.bad_class_two_impossible
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:48:33.949141+00:00
-- url     : https://prove2.me/submissions/4fdc59b1-115d-4ef3-a534-63f8b604a1d2

import Definitions.hex_29.hex_d6.Def_QseriesFormalization_Ch10_IotaReflection
import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution :
    (2 : ZMod 3) + (2 : ZMod 3) ≠ (-1 : ZMod 3) := by
  decide
end QseriesFormalization.Ch10
