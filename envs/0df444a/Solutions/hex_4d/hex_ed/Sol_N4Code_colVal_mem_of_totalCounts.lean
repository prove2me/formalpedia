-- Prove2me | solution 1 for N4Code.colVal_mem_of_totalCounts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:57:15.433336+00:00
-- url     : https://prove2.me/submissions/c9b523da-0761-44a9-a7a6-d6154e068f31

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (S : Finset ℕ)
    (h : totalCounts C S = n) (t : Fin n) : colVal (C t) ∈ S := by
  by_contra hnot
  have hf : ∀ u : Fin n, u ∈ Finset.univ →
      (if colVal (C u) ∈ S then 1 else 0) ≤ 1 := by
    intro u _
    by_cases hu : colVal (C u) ∈ S <;> simp [hu]
  have hlt0 : (if colVal (C t) ∈ S then 1 else 0) < 1 := by
    simp [hnot]
  have hsumlt : (∑ u : Fin n, if colVal (C u) ∈ S then 1 else 0) <
      ∑ u : Fin n, (1 : ℕ) := by
    exact Finset.sum_lt_sum hf ⟨t, Finset.mem_univ t, hlt0⟩
  have hsum_eq : (∑ u : Fin n, if colVal (C u) ∈ S then 1 else 0) =
      totalCounts C S := by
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
  rw [hsum_eq, h] at hsumlt
  simp at hsumlt
end N4Code
