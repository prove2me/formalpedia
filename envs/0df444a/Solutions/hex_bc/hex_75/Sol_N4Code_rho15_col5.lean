-- Prove2me | solution 1 for N4Code.rho15_col5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:46.266367+00:00
-- url     : https://prove2.me/submissions/a1da1ea0-ff8b-49c1-9e41-34b410c7ae7c

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution : rowPermute rho15 col5 = col3 := by decide
end N4Code
