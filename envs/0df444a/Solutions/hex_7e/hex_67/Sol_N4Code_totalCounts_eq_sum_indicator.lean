-- Prove2me | solution 1 for N4Code.totalCounts_eq_sum_indicator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:01:44.826158+00:00
-- url     : https://prove2.me/submissions/45b62f4c-87b1-4f6d-a121-52e195ce5949

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (S : Finset ℕ) :
    totalCounts C S = ∑ u : Fin n, if colVal (C u) ∈ S then 1 else 0 := by
  symm
  rw [show (∑ u : Fin n, if colVal (C u) ∈ S then 1 else 0) =
        ∑ u : Fin n, ∑ i ∈ S, if colVal (C u) = i then 1 else 0 by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : colVal (C u) ∈ S
        · rw [Finset.sum_ite_eq]
        · simp [hu]]
  rw [totalCounts]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  unfold count
  rfl
end N4Code
