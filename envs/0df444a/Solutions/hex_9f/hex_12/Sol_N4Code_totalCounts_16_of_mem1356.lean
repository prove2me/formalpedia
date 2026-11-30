-- Prove2me | solution 1 for N4Code.totalCounts_16_of_mem1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:17.04478+00:00
-- url     : https://prove2.me/submissions/c0009647-6148-4921-8727-945e36a01638

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_7e.hex_67.Thm_N4Code_totalCounts_eq_sum_indicator

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (h : ∀ t : Fin n, colVal (C t) ∈ ({1,3,5,6} : Finset ℕ)) :
    totalCounts C {1,2,3,4,5,6} = n := by
  rw [totalCounts_eq_sum_indicator]
  trans ∑ u : Fin n, (1 : ℕ)
  · apply Finset.sum_congr rfl
    intro u _
    have hm := h u
    have h16 : colVal (C u) ∈ ({1,2,3,4,5,6} : Finset ℕ) := by
      simp [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with h1 | h3 | h5 | h6 <;> simp [*]
    simp [h16]
  · simp
end N4Code
