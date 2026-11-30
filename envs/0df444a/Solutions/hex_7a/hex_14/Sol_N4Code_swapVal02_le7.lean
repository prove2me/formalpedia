-- Prove2me | solution 1 for N4Code.swapVal02_le7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:46.998954+00:00
-- url     : https://prove2.me/submissions/0d2950a0-5b43-4cf7-b133-ff6b7c813f3e

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (v : ℕ) (h : v ≤ 7) : swapVal02 v ≤ 7 := by
  unfold swapVal02
  split_ifs <;> omega
end N4Code
