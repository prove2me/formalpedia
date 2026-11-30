-- Prove2me | solution 1 for N4Code.swapVal01_le7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:23:25.662135+00:00
-- url     : https://prove2.me/submissions/453bbffd-aacc-4669-858a-77b724737cec

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (v : ℕ) (h : v ≤ 7) : swapVal01 v ≤ 7 := by
  unfold swapVal01
  split_ifs <;> omega
end N4Code
