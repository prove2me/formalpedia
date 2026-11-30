-- Prove2me | solution 1 for N4Code.swap13_0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:45.728885+00:00
-- url     : https://prove2.me/submissions/7947abe2-5b70-463b-a670-ff85bb3bf9c7

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : swap13 0 = (0 : Fin 4) := by decide
end N4Code
