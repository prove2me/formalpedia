-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.region_value_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:00:56.421332+00:00
-- url     : https://prove2.me/submissions/0f299aff-5aa3-47ea-b19a-9658507e5dc6

import Theorems.hex_0a.hex_63.Thm_ChenCapacityTerminals_Exact_redirect_restriction

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution (G : Network) (r t : ℕ) (C X : Finset ℕ) (hG : G.Valid) (hr : r ∉ C)
    (hC : C ⊆ G.vertices) (hX : OptimalPair G r t X) (hXC : X ⊆ C) :
    OptimalPair ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ r t X ∧
    ∀ Y, OptimalPair ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
        (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ r t Y →
      OptimalPair G r t Y ∧ cut G Y = cut G X := by
  have hcut := (redirect_restriction G r C (fun _ => 0) hG hr).1
  obtain ⟨⟨⟨hXV, hXne, hrX⟩, htX⟩, hXopt⟩ := hX
  have hsub : ∀ Y : Finset ℕ, Y ⊆ insert r C → r ∉ Y → Y ⊆ C := by
    intro Y hY hrY y hy
    rcases Finset.mem_insert.1 (hY hy) with h | h
    · exact absurd (h ▸ hy) hrY
    · exact h
  have hXpair : PairSide ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
      (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ r t X :=
    ⟨⟨hXC.trans (Finset.subset_insert _ _), hXne, hrX⟩, htX⟩
  have hopt : OptimalPair ⟨insert r C, (G.arcs.filter (fun e => e.head ∈ C)).map
      (fun e => ⟨if e.tail ∈ C then e.tail else r, e.head, e.capacity⟩)⟩ r t X := by
    refine ⟨hXpair, fun Y hY => ?_⟩
    obtain ⟨⟨hYV, hYne, hrY⟩, htY⟩ := hY
    have hYC := hsub Y hYV hrY
    rw [hcut X hXC, hcut Y hYC]
    exact hXopt Y ⟨⟨hYC.trans hC, hYne, hrY⟩, htY⟩
  refine ⟨hopt, fun Y hY => ?_⟩
  obtain ⟨⟨⟨hYV, hYne, hrY⟩, htY⟩, hYopt⟩ := hY
  have hYC := hsub Y hYV hrY
  have h1 := hYopt X hXpair
  rw [hcut Y hYC, hcut X hXC] at h1
  have hYG : PairSide G r t Y := ⟨⟨hYC.trans hC, hYne, hrY⟩, htY⟩
  have h2 := hXopt Y hYG
  refine ⟨⟨hYG, fun Z hZ => le_trans h1 (hXopt Z hZ)⟩, le_antisymm h1 h2⟩
