-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.cut_submodular_uncrossing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:05:28.670137+00:00
-- url     : https://prove2.me/submissions/c3cdcd68-df6c-4951-a71b-19c5d73f30f2

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTUncross

lemma cut_submod (G : Network) (hV : G.Valid) (S B : Finset ℕ) :
    cut G (S ∪ B) + cut G (S ∩ B) ≤ cut G S + cut G B := by
  unfold cut weight
  rw [← List.sum_map_add, ← List.sum_map_add]
  apply List.sum_le_sum
  intro e he
  have htV := (hV e he).1
  have hc := (hV e he).2.2
  simp only [mem_sdiff, mem_union, mem_inter]
  by_cases h1 : e.tail ∈ S <;> by_cases h2 : e.tail ∈ B <;> by_cases h3 : e.head ∈ S <;>
    by_cases h4 : e.head ∈ B <;> simp [h1, h2, h3, h4, htV, hc]

end CCTUncross

open CCTUncross in
theorem solution (G : Network) (hV : G.Valid) (r : ℕ) :
    -- the entering-cut function is submodular ...
    (∀ S B : Finset ℕ, cut G (S ∪ B) + cut G (S ∩ B) ≤ cut G S + cut G B) ∧
    -- ... so intersecting rooted optima are closed under ∩ and ∪ ...
    (∀ S B : Finset ℕ, OptimalRoot G r S → OptimalRoot G r B → (S ∩ B).Nonempty →
      OptimalRoot G r (S ∩ B) ∧ OptimalRoot G r (S ∪ B)) ∧
    -- ... and minimum r-t sink sides are closed under ∩ and ∪
    (∀ (t : ℕ) (S B : Finset ℕ), OptimalPair G r t S → OptimalPair G r t B →
      OptimalPair G r t (S ∩ B) ∧ OptimalPair G r t (S ∪ B)) := by
  refine ⟨cut_submod G hV, ?_, ?_⟩
  · rintro S B ⟨⟨hSV, hSne, hrS⟩, hS⟩ ⟨⟨hBV, hBne, hrB⟩, hB⟩ hne
    have hI : RootSide G r (S ∩ B) :=
      ⟨fun x hx => hSV (mem_inter.mp hx).1, hne, fun h => hrS (mem_inter.mp h).1⟩
    have hU : RootSide G r (S ∪ B) :=
      ⟨union_subset hSV hBV, hSne.mono subset_union_left, fun h => by
        rcases mem_union.mp h with h | h
        · exact hrS h
        · exact hrB h⟩
    have h1 := hS _ hI
    have h2 := hS _ hU
    have h3 := hB S ⟨hSV, hSne, hrS⟩
    have h4 := cut_submod G hV S B
    refine ⟨⟨hI, fun Y hY => ?_⟩, ⟨hU, fun Y hY => ?_⟩⟩
    · have := hS Y hY; linarith
    · have := hS Y hY; linarith
  · rintro t S B ⟨⟨⟨hSV, hSne, hrS⟩, htS⟩, hS⟩ ⟨⟨⟨hBV, hBne, hrB⟩, htB⟩, hB⟩
    have hI : PairSide G r t (S ∩ B) :=
      ⟨⟨fun x hx => hSV (mem_inter.mp hx).1, ⟨t, mem_inter.mpr ⟨htS, htB⟩⟩,
        fun h => hrS (mem_inter.mp h).1⟩, mem_inter.mpr ⟨htS, htB⟩⟩
    have hU : PairSide G r t (S ∪ B) :=
      ⟨⟨union_subset hSV hBV, ⟨t, mem_union_left _ htS⟩, fun h => by
        rcases mem_union.mp h with h | h
        · exact hrS h
        · exact hrB h⟩, mem_union_left _ htS⟩
    have h1 := hS _ hI
    have h2 := hS _ hU
    have h3 := hB S ⟨⟨hSV, hSne, hrS⟩, htS⟩
    have h4 := cut_submod G hV S B
    refine ⟨⟨hI, fun Y hY => ?_⟩, ⟨hU, fun Y hY => ?_⟩⟩
    · have := hS Y hY; linarith
    · have := hS Y hY; linarith
