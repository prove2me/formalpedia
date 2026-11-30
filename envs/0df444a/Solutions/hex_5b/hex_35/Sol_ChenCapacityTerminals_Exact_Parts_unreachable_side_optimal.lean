-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Parts.unreachable_side_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:21:05.861288+00:00
-- url     : https://prove2.me/submissions/b3890075-3317-46f1-af90-9c9b92e606b6

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (G : Network) (hV : G.Valid) (r : ℕ) (v : ℕ) (hv : v ∈ G.vertices)
    (hunr : ¬ PositiveReachable G r v) :
    -- the vertices not reachable from r on positive arcs form a rooted sink side of value zero,
    -- which is therefore a rooted minimum cut
    ∃ Z : Finset ℕ, v ∈ Z ∧ (∀ u ∈ Z, ¬ PositiveReachable G r u) ∧
      (∀ u ∈ G.vertices, ¬ PositiveReachable G r u → u ∈ Z) ∧
      cut G Z = 0 ∧ OptimalRoot G r Z := by
  classical
  let Z := G.vertices.filter fun u => ¬ PositiveReachable G r u
  have hcut0 : cut G Z = 0 := by
    unfold cut weight
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    split_ifs with h
    · obtain ⟨ht, hh⟩ := h
      have htR : PositiveReachable G r e.tail := by
        rw [mem_sdiff] at ht
        by_contra hR
        exact ht.2 (mem_filter.mpr ⟨ht.1, hR⟩)
      have hhZ := (mem_filter.mp hh).2
      rcases (hV e he).2.2.lt_or_eq with hpos | h0
      · exact absurd (htR.tail ⟨e, he, rfl, rfl, hpos⟩) hhZ
      · exact h0.symm
    · rfl
  have hnn : ∀ Y, 0 ≤ cut G Y := by
    intro Y
    unfold cut weight
    apply List.sum_nonneg
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    split_ifs
    · exact (hV e he).2.2
    · exact le_refl 0
  have hvZ : v ∈ Z := mem_filter.mpr ⟨hv, hunr⟩
  refine ⟨Z, hvZ, fun u hu => (mem_filter.mp hu).2, fun u hu h => mem_filter.mpr ⟨hu, h⟩, hcut0,
    ⟨⟨filter_subset _ _, ⟨v, hvZ⟩, fun hr => (mem_filter.mp hr).2 Relation.ReflTransGen.refl⟩,
      fun Y _ => hcut0 ▸ hnn Y⟩⟩
