-- Prove2me | solution 1 for N4Code.lm_types_1357
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:36.932923+00:00
-- url     : https://prove2.me/submissions/4a8e48df-2413-4f88-8ac6-94b80af32923

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts
import Theorems.hex_59.hex_4d.Thm_N4Code_lm_columns17_total

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution (C : Code n)
    (hcols : ∀ t : Fin n, 1 ≤ colVal (C t) ∧ colVal (C t) ≤ 7)
    (h2 : count C 2 = 0) (h4 : count C 4 = 0) (h6 : count C 6 = 0) (t : Fin n) :
    colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 7 := by
  have h17 := lm_columns17_total C hcols
  have htot : totalCounts C ({1, 3, 5, 7} : Finset ℕ) = n := by
    unfold totalCounts
    simp [Finset.sum_insert]
    unfold totalCounts at h17
    simp [Finset.sum_insert] at h17
    omega
  simpa [Finset.mem_insert, Finset.mem_singleton] using
    (colVal_mem_of_totalCounts C ({1, 3, 5, 7} : Finset ℕ) htot t)
end N4Code
