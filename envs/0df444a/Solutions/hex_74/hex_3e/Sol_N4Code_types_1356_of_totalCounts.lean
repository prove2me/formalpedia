-- Prove2me | solution 1 for N4Code.types_1356_of_totalCounts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:04.236276+00:00
-- url     : https://prove2.me/submissions/1053829d-6dcf-4912-a02a-885f766517da

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_4d.hex_ed.Thm_N4Code_colVal_mem_of_totalCounts

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (h : totalCounts C {1, 3, 5, 6} = n) (t : Fin n) :
    colVal (C t) = 1 ∨ colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 := by
  have hm : colVal (C t) ∈ ({1, 3, 5, 6} : Finset ℕ) :=
    colVal_mem_of_totalCounts C {1, 3, 5, 6} h t
  simp [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with h1 | h3 | h5 | h6
  · exact Or.inl h1
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inl h5))
  · exact Or.inr (Or.inr (Or.inr h6))
end N4Code
