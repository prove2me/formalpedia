-- Prove2me | solution 1 for N4Code.testBit3_eq_false_of_le7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:03:54.9798+00:00
-- url     : https://prove2.me/submissions/cf47d04a-3333-4573-ae8b-575564473aae

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (v : ℕ) (h : v ≤ 7) : v.testBit 3 = false := by
  interval_cases v <;> decide
end N4Code
