-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppB.padding_excluded
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:44.30867+00:00
-- url     : https://prove2.me/submissions/074b9153-149b-46d8-9341-f485e0709369

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution (G : Network) (hG : G.Valid) (X : Finset ℕ) (r d s : ℕ) (L H : ℝ) (hLH : L < H)
    (hr : r ∉ X) (hcut : cut G X ≤ L) (hL : L < 4 * d + 1)
    -- 4d + 1 guards, each receiving a heavy arc from the root
    (guards : List ℕ) (hlen : guards.length = 4 * d + 1)
    (hheavy : ∀ g ∈ guards, (⟨r, g, H⟩ : Arc) ∈ G.arcs)
    -- a padding set v 0, …, v (s-1) (v 0 is the paper's v₁): every guard sends one unit to v 0
    -- (distinct arc records), and v 0 sends H to every other v j
    (v : ℕ → ℕ) (hunit : (guards.map fun g => (⟨g, v 0, 1⟩ : Arc)).Sublist G.arcs)
    (hpad : ∀ j, 0 < j → j < s → (⟨v 0, v j, H⟩ : Arc) ∈ G.arcs) :
    -- a side of cost at most L contains no guard and no padding vertex
    (∀ g ∈ guards, g ∉ X) ∧ ∀ j < s, v j ∉ X := by
  classical
  -- a single entering arc
  have h1 : ∀ e ∈ G.arcs, e.tail ∉ X → e.head ∈ X → e.capacity ≤ cut G X := by
    intro e he ht hh
    have hv := hG e he
    unfold cut weight
    have hmem : (if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0) ∈
        G.arcs.map (fun e => if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0) :=
      List.mem_map.mpr ⟨e, he, rfl⟩
    have hle := List.single_le_sum (fun x hx => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
      split_ifs
      · exact (hG f hf).2.2
      · exact le_refl 0) _ hmem
    rwa [if_pos ⟨Finset.mem_sdiff.mpr ⟨hv.1, ht⟩, hh⟩] at hle
  have hguard : ∀ g ∈ guards, g ∉ X := by
    intro g hg hgX
    have := h1 _ (hheavy g hg) hr hgX
    simp only at this
    linarith
  refine ⟨hguard, ?_⟩
  have hv0 : v 0 ∉ X := by
    intro h0
    set S := guards.map fun g => (⟨g, v 0, 1⟩ : Arc)
    have hS : (S.map Arc.capacity).sum ≤ cut G X := by
      unfold cut weight
      set f : Arc → ℝ := fun e => if e.tail ∈ G.vertices \ X ∧ e.head ∈ X then e.capacity else 0
      have hmap : S.map Arc.capacity = S.map f := by
        apply List.map_congr_left
        intro a ha
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
        have hgV := (hG _ (hunit.subset ha)).1
        simp only [f]
        rw [if_pos ⟨Finset.mem_sdiff.mpr ⟨hgV, hguard g hg⟩, h0⟩]
      rw [hmap]
      refine (hunit.map f).sum_le_sum ?_
      intro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      simp only [f]
      split_ifs
      · exact (hG a ha).2.2
      · exact le_refl 0
    have hsum : (S.map Arc.capacity).sum = 4 * d + 1 := by
      simp only [S, List.map_map, Function.comp_def, List.map_const', List.sum_replicate, hlen,
        nsmul_eq_mul, mul_one]
      push_cast; ring
    linarith
  intro j hj hjX
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact hv0 hjX
  · have := h1 _ (hpad j hjpos hj) hv0 hjX
    simp only at this
    linarith
