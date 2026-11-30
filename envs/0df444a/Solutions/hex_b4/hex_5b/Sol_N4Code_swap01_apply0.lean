-- Prove2me | solution 1 for N4Code.swap01_apply0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:49.494317+00:00
-- url     : https://prove2.me/submissions/bc874c4b-1b39-4b43-aadc-dfc814973961

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : swap01 0 = (1 : Fin 4) := by decide
end N4Code
