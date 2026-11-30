-- Prove2me | solution 1 for N4Code.count_ge_two_of_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:45.286834+00:00
-- url     : https://prove2.me/submissions/be20c983-14e8-4518-8af5-c5bd0fd3773e

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_8c.hex_dd.Thm_N4Code_count_eq_card


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (i : ℕ) (t1 t2 : Fin n)
    (hne : t1 ≠ t2) (h1 : colVal (C t1) = i) (h2 : colVal (C t2) = i) :
    2 ≤ count C i := by
  have hmem1 : t1 ∈ (Finset.univ.filter fun t : Fin n => colVal (C t) = i) := by
    simp [h1]
  have hmem2 : t2 ∈ (Finset.univ.filter fun t : Fin n => colVal (C t) = i) := by
    simp [h2]
  have hpair : ({t1, t2} : Finset (Fin n)) ⊆
      (Finset.univ.filter fun t : Fin n => colVal (C t) = i) := by
    intro t ht
    simp [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hmem1
    · exact hmem2
  have hcard : 2 ≤ (Finset.univ.filter fun t : Fin n => colVal (C t) = i).card := by
    calc
      2 = ({t1, t2} : Finset (Fin n)).card := by
            rw [Finset.card_insert_of_notMem]
            · simp
            · simp [hne]
      _ ≤ (Finset.univ.filter fun t : Fin n => colVal (C t) = i).card :=
        Finset.card_le_card hpair
  simpa [count_eq_card] using hcard
end N4Code
