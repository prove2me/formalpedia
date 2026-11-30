-- Prove2me | solution 1 for N4Code.swapVal01_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:31.026645+00:00
-- url     : https://prove2.me/submissions/cda48fea-637c-4f9c-b5f1-5f74516f980c

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : swapVal01 6 = 5 := by decide
end N4Code
