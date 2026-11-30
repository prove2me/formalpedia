-- Prove2me | solution 1 for N4Code.swapVal01_7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:31:40.757876+00:00
-- url     : https://prove2.me/submissions/c03076f4-7530-4de4-a54b-24dd66fad8b7

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : swapVal01 7 = 4 := by decide
end N4Code
