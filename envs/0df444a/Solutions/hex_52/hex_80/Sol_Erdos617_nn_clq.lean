-- Prove2me | solution 1 for Erdos617.nn_clq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:41.913706+00:00
-- url     : https://prove2.me/submissions/b472290d-1ef2-4a82-a14c-332ed7c66329

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma mem_nn {v x : V} {W : Finset V} : x ∈ nn G v W ↔ x ∈ W ∧ x ≠ v ∧ ¬ G.Adj v x := by
  unfold nn; rw [Finset.mem_filter, Finset.mem_erase]; tauto

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {x : V} {U : Finset V} (hx : x ∈ U) (hα : AlphaLe G U 2) : Clq G (nn G x U) := by
  intro y hy z hz hyz
  by_contra hadj
  have hy' := mem_nn.mp hy
  have hz' := mem_nn.mp hz
  have hI : Indep G {x, y, z} := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | exact hy'.2.2
      | exact hz'.2.2
      | exact fun h => hy'.2.2 h.symm
      | exact fun h => hz'.2.2 h.symm
      | exact hadj
      | exact fun h => hadj h.symm
  have hsub : ({x, y, z} : Finset V) ⊆ U := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hx
    · exact hy'.1
    · exact hz'.1
  have := hα _ hsub hI
  have hxy : x ≠ y := fun h => hy'.2.1 h.symm
  have hxz : x ≠ z := fun h => hz'.2.1 h.symm
  rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
    Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
  omega
