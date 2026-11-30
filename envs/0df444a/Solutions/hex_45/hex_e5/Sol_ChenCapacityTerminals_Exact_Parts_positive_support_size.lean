-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Parts.positive_support_size
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:07:57.226948+00:00
-- url     : https://prove2.me/submissions/eb17fdfe-8f45-4322-b94e-65c39ca359ea

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

lemma sc_sum_nonpos {α : Type} (l : List α) (f : α → ℝ) (h : ∀ x ∈ l, f x ≤ 0) :
    (l.map f).sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    linarith

theorem solution (G : Network) (r : ℕ) (hr : r ∈ G.vertices)
    -- no zero rooted cut (what the initial reachability test certifies)
    (hpos : ∀ X, RootSide G r X → 0 < cut G X) :
    -- the coalesced positive support: distinct ordered endpoint pairs of positive arcs
    let S : Finset (ℕ × ℕ) :=
      ((G.arcs.filter fun e => decide (0 < e.capacity)).map fun e => (e.tail, e.head)).toFinset
    -- every nonroot vertex is the head of a positive support arc from another vertex ...
    (∀ v ∈ G.vertices, v ≠ r → ∃ u ∈ G.vertices, u ≠ v ∧ (u, v) ∈ S) ∧
    -- ... hence the coalesced arc count satisfies m ≥ n - 1
    G.vertices.card - 1 ≤ S.card ∧ G.vertices.card - 1 ≤ G.arcs.length := by
  intro S
  have hin : ∀ v ∈ G.vertices, v ≠ r → ∃ u ∈ G.vertices, u ≠ v ∧ (u, v) ∈ S := by
    intro v hv hvr
    have hside : RootSide G r {v} :=
      ⟨singleton_subset_iff.2 hv, singleton_nonempty v, fun h => hvr (mem_singleton.1 h).symm⟩
    have hc := hpos {v} hside
    by_contra hno
    push_neg at hno
    have : cut G {v} ≤ 0 := by
      unfold cut weight
      apply sc_sum_nonpos
      intro e he
      split_ifs with h
      · obtain ⟨h1, h2⟩ := h
        rw [mem_sdiff, mem_singleton] at h1
        rw [mem_singleton] at h2
        by_contra hcap
        push_neg at hcap
        apply hno e.tail h1.1 h1.2
        rw [← h2]
        simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨e, ⟨he, hcap⟩, rfl⟩
      · exact le_rfl
    linarith
  refine ⟨hin, ?_, ?_⟩
  · have hsub : G.vertices.erase r ⊆ S.image Prod.snd := by
      intro v hv
      obtain ⟨hvr, hvV⟩ := mem_erase.1 hv
      obtain ⟨u, -, -, huv⟩ := hin v hvV hvr
      exact mem_image.2 ⟨(u, v), huv, rfl⟩
    have h1 := card_le_card hsub
    have h2 : (S.image Prod.snd).card ≤ S.card := card_image_le
    rw [card_erase_of_mem hr] at h1
    omega
  · have hsub : G.vertices.erase r ⊆
        (((G.arcs.filter fun e => decide (0 < e.capacity)).map fun e => e.head)).toFinset := by
      intro v hv
      obtain ⟨hvr, hvV⟩ := mem_erase.1 hv
      obtain ⟨u, -, -, huv⟩ := hin v hvV hvr
      simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq] at huv
      obtain ⟨e, he, hee⟩ := huv
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨e, he, (Prod.mk.inj hee).2⟩
    have h1 := card_le_card hsub
    have h2 := List.toFinset_card_le
      ((G.arcs.filter fun e => decide (0 < e.capacity)).map fun e => e.head)
    have h3 : ((G.arcs.filter fun e => decide (0 < e.capacity)).map fun e => e.head).length ≤
        G.arcs.length := by
      rw [List.length_map]; exact List.length_filter_le _ _
    rw [card_erase_of_mem hr] at h1
    omega
