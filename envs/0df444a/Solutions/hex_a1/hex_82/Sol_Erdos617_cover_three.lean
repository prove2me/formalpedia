-- Prove2me | solution 1 for Erdos617.cover_three
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:42.086374+00:00
-- url     : https://prove2.me/submissions/492d6182-9c8f-4246-8a09-64503550e843

import Mathlib
import Definitions.hex_03.hex_42.Def_E617_Tools

section
open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos617

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable {G}

lemma dg_eq_card (v : V) (W : Finset V) : dg G v W = (W.filter (G.Adj v)).card := by
  rw [dg, Finset.card_filter]

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {W U : Finset V} {a b c : V} (hUW : U ⊆ W) (ha : a ∈ W) (hb : b ∈ W)
    (hc : c ∈ W) (haU : a ∉ U) (hbU : b ∉ U) (hcU : c ∉ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (nab : ¬ G.Adj a b) (nac : ¬ G.Adj a c) (nbc : ¬ G.Adj b c) (hα : AlphaLe G W 3) :
    U.card ≤ dg G a U + dg G b U + dg G c U := by
  have hcov : U ⊆ U.filter (G.Adj a) ∪ U.filter (G.Adj b) ∪ U.filter (G.Adj c) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    have n1 := h1 hu; have n2 := h2 hu; have n3 := h3 hu
    have hI : Indep G {a, b, c, u} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact nab | exact nac | exact nbc | exact n1 | exact n2 | exact n3
        | exact fun h => nab h.symm | exact fun h => nac h.symm | exact fun h => nbc h.symm
        | exact fun h => n1 h.symm | exact fun h => n2 h.symm | exact fun h => n3 h.symm
    have hsub : ({a, b, c, u} : Finset V) ⊆ W := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
      · exact hUW hu
    have := hα _ hsub hI
    have hau : a ≠ u := fun h => haU (h ▸ hu)
    have hbu : b ≠ u := fun h => hbU (h ▸ hu)
    have hcu : c ≠ u := fun h => hcU (h ▸ hu)
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, hau]),
      Finset.card_insert_of_notMem (by simp [hbc, hbu]),
      Finset.card_insert_of_notMem (by simp [hcu]), Finset.card_singleton] at this
    omega
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (U.filter (G.Adj a) ∪ U.filter (G.Adj b)) (U.filter (G.Adj c))
  have := Finset.card_union_le (U.filter (G.Adj a)) (U.filter (G.Adj b))
  rw [dg_eq_card, dg_eq_card, dg_eq_card]
  omega
