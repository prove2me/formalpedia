-- Prove2me | solution 1 for N4Code.count_replace_1_3_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:16.232094+00:00
-- url     : https://prove2.me/submissions/6ea0cb0d-d76f-47b5-a1ea-0d768348ed7b

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_15.hex_c8.Thm_N4Code_count_replace_dec


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (t : Fin n) (ht : C t = col1) :
    count (replaceColumn C t col3) 1 = count C 1 - 1 := by
  exact count_replace_dec C t col3 1 (by rw [ht]; decide) (by decide)
end N4Code
