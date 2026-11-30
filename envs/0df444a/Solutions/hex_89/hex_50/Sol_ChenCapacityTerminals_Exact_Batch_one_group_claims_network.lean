-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Batch.one_group_claims_network
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:25:06.203929+00:00
-- url     : https://prove2.me/submissions/83d9e3e8-321d-4fd5-82b0-4e45e8033210

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace CCTL31

lemma cut_nonneg (G : Network) (hV : G.Valid) (X : Finset ℕ) : 0 ≤ cut G X := by
  unfold cut weight
  apply List.sum_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨e, he, rfl⟩ := hx
  split_ifs
  · exact (hV e he).2.2
  · exact le_refl 0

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

end CCTL31

open CCTL31 in
theorem solution (G : Network) (hV : G.Valid) (q : ℕ) (J B : Finset ℕ) (U : ℝ) (hU : 0 ≤ U)
    (hBV : B ⊆ G.vertices \ {q})
    -- B minimizes f(X) - U |J ∩ X| over all sets of nonroots
    (hB : ∀ X ⊆ G.vertices \ {q}, cut G B - U * (J ∩ B).card ≤ cut G X - U * (J ∩ X).card) :
    -- equation (4): every rooted set S pays U for each terminal it adds outside B
    (∀ S ⊆ G.vertices \ {q}, U * (J ∩ (S \ B)).card ≤ cut G S - cut G (S ∩ B)) ∧
    -- part 1: every t ∈ J \ B has q-to-t minimum-cut value at least U
    (∀ t ∈ J, t ∉ B → ∀ S, PairSide G q t S → U ≤ cut G S) ∧
    -- part 2: every t ∈ J ∩ B has a minimum q-to-t sink side contained in B
    (∀ t ∈ J, t ∈ B → ∀ S, PairSide G q t S →
      PairSide G q t (S ∩ B) ∧ S ∩ B ⊆ B ∧ cut G (S ∩ B) ≤ cut G S) := by
  have heq4 : ∀ S ⊆ G.vertices \ {q}, U * (J ∩ (S \ B)).card ≤ cut G S - cut G (S ∩ B) := by
    intro S hS
    have hSB : S ∪ B ⊆ G.vertices \ {q} := union_subset hS hBV
    have h1 := hB (S ∪ B) hSB
    have hcard : ((J ∩ (S ∪ B)).card : ℝ) = (J ∩ B).card + (J ∩ (S \ B)).card := by
      have : J ∩ (S ∪ B) = (J ∩ B) ∪ (J ∩ (S \ B)) := by
        ext x; simp only [mem_inter, mem_union, mem_sdiff]; tauto
      rw [this, card_union_of_disjoint]
      · push_cast; ring
      · rw [disjoint_left]
        intro x hx hx'
        exact (mem_sdiff.mp (mem_inter.mp hx').2).2 (mem_inter.mp hx).2
    have h2 := cut_submod G hV S B
    rw [hcard] at h1
    linarith
  have hside : ∀ t S, PairSide G q t S → S ⊆ G.vertices \ {q} := by
    rintro t S ⟨⟨hSV, -, hqS⟩, -⟩ x hx
    rw [mem_sdiff, mem_singleton]
    exact ⟨hSV hx, fun h => hqS (h ▸ hx)⟩
  refine ⟨heq4, ?_, ?_⟩
  · intro t htJ htB S hS
    have h := heq4 S (hside t S hS)
    have hpos : 1 ≤ (J ∩ (S \ B)).card :=
      card_pos.mpr ⟨t, mem_inter.mpr ⟨htJ, mem_sdiff.mpr ⟨hS.2, htB⟩⟩⟩
    have hpos' : (1 : ℝ) ≤ (J ∩ (S \ B)).card := by exact_mod_cast hpos
    have hn := cut_nonneg G hV (S ∩ B)
    nlinarith
  · intro t _ htB S hS
    have h := heq4 S (hside t S hS)
    have hnn : (0 : ℝ) ≤ U * (J ∩ (S \ B)).card := mul_nonneg hU (Nat.cast_nonneg _)
    obtain ⟨⟨hSV, -, hqS⟩, htS⟩ := hS
    refine ⟨⟨⟨fun x hx => hSV (mem_inter.mp hx).1, ⟨t, mem_inter.mpr ⟨htS, htB⟩⟩,
      fun h => hqS (mem_inter.mp h).1⟩, mem_inter.mpr ⟨htS, htB⟩⟩, inter_subset_right, ?_⟩
    linarith
