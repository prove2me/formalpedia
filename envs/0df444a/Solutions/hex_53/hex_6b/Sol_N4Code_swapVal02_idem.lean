-- Prove2me | solution 1 for N4Code.swapVal02_idem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:26.858807+00:00
-- url     : https://prove2.me/submissions/daf797a4-d2ac-41ee-9f44-14976f93cd12

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (i : ℕ) : swapVal02 (swapVal02 i) = i := by
  by_cases h2 : i = 2 <;> by_cases h7 : i = 7 <;> by_cases h3 : i = 3 <;>
    by_cases h6 : i = 6 <;> simp [swapVal02, h2, h7, h3, h6]
end N4Code
