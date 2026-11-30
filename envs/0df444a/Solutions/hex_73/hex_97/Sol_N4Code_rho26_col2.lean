-- Prove2me | solution 1 for N4Code.rho26_col2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:50.488043+00:00
-- url     : https://prove2.me/submissions/20a79fbf-e747-4d53-85a0-0d1a488a4ad2

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : rowPermute rho26 (colOfNat 2) = col1 := by decide
end N4Code
