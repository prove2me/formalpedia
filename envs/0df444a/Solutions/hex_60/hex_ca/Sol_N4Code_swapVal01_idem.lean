-- Prove2me | solution 1 for N4Code.swapVal01_idem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:11.569035+00:00
-- url     : https://prove2.me/submissions/ad0819b4-9399-4c8f-b0ed-96d906d4be08

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (i : ℕ) : swapVal01 (swapVal01 i) = i := by
  by_cases h4 : i = 4 <;> by_cases h5 : i = 5 <;> by_cases h6 : i = 6 <;>
    by_cases h7 : i = 7 <;> simp [swapVal01, h4, h5, h6, h7]
end N4Code
