-- Prove2me | solution 1 for Erdos617.cover_two
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:40:42.019415+00:00
-- url     : https://prove2.me/submissions/1649c65a-25e6-4d3b-a4bf-cba64ec48651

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

lemma Clq.mono {S T : Finset V} (h : Clq G T) (hST : S ⊆ T) : Clq G S :=
  fun x hx y hy hxy => h x (hST hx) y (hST hy) hxy

lemma hasK6_of_clq {W B : Finset V} (hB : B ⊆ W) (hc : 6 ≤ B.card) (hq : Clq G B) :
    HasK6 G W := by
  obtain ⟨B', hB', hc'⟩ := Finset.exists_subset_card_eq hc
  exact ⟨B', hB'.trans hB, hc', hq.mono hB'⟩

end Erdos617
end

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Erdos617
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem solution {W U : Finset V} {a a' : V} (hUW : U ⊆ W) (ha : a ∈ W) (ha' : a' ∈ W)
    (haU : a ∉ U) (ha'U : a' ∉ U) (hne : a ≠ a') (hnadj : ¬ G.Adj a a')
    (hα : AlphaLe G W 3) (hK : ¬ HasK6 G W) :
    U.card ≤ dg G a U + dg G a' U + 5 := by
  obtain ⟨T, hT⟩ : ∃ T, T = U.filter (fun u => ¬ G.Adj a u ∧ ¬ G.Adj a' u) := ⟨_, rfl⟩
  have hTq : Clq G T := by
    intro y hy z hz hyz
    by_contra hadj
    rw [hT, Finset.mem_filter] at hy hz
    have hI : Indep G {a, a', y, z} := by
      intro p hp q hq hpq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hpq
        | exact hnadj
        | exact fun h => hnadj h.symm
        | exact hy.2.1 | exact hy.2.2 | exact hz.2.1 | exact hz.2.2
        | exact fun h => hy.2.1 h.symm | exact fun h => hy.2.2 h.symm
        | exact fun h => hz.2.1 h.symm | exact fun h => hz.2.2 h.symm
        | exact hadj | exact fun h => hadj h.symm
    have hsub : ({a, a', y, z} : Finset V) ⊆ W := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ha
      · exact ha'
      · exact hUW hy.1
      · exact hUW hz.1
    have := hα _ hsub hI
    have hay : a ≠ y := fun h => haU (h ▸ hy.1)
    have haz : a ≠ z := fun h => haU (h ▸ hz.1)
    have ha'y : a' ≠ y := fun h => ha'U (h ▸ hy.1)
    have ha'z : a' ≠ z := fun h => ha'U (h ▸ hz.1)
    rw [Finset.card_insert_of_notMem (by simp [hne, hay, haz]),
      Finset.card_insert_of_notMem (by simp [ha'y, ha'z]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton] at this
    omega
  have hT5 : T.card ≤ 5 := by
    by_contra h
    exact hK (hasK6_of_clq ((hT ▸ Finset.filter_subset _ _).trans hUW) (by omega) hTq)
  have hcov : U ⊆ U.filter (G.Adj a) ∪ U.filter (G.Adj a') ∪ T := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h1 : G.Adj a u
    · left; left; exact ⟨hu, h1⟩
    · by_cases h2 : G.Adj a' u
      · left; right; exact ⟨hu, h2⟩
      · right; rw [hT, Finset.mem_filter]; exact ⟨hu, h1, h2⟩
  have := Finset.card_le_card hcov
  have := Finset.card_union_le (U.filter (G.Adj a) ∪ U.filter (G.Adj a')) T
  have := Finset.card_union_le (U.filter (G.Adj a)) (U.filter (G.Adj a'))
  rw [dg_eq_card, dg_eq_card]
  omega
