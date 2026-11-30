-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Sched.pinned_batches_global_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:22:42.66364+00:00
-- url     : https://prove2.me/submissions/31c4f826-d859-4bea-8a45-57e2377630d5

import Theorems.hex_d0.hex_85.Thm_ChenCapacityTerminals_Exact_Sched_pinned_batches_oracle_correct
import Theorems.hex_dc.hex_e7.Thm_ChenCapacityTerminals_Exact_reverse_cut_complement

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices.erase r).Nonempty)
    (J : ℕ → Finset ℕ) (K : ℕ) (hJ : ∀ k, J k ⊆ G.vertices.erase r)
    (hcover : ∀ v ∈ G.vertices.erase r, ∃ k ≤ K, v ∈ J k) :
    -- the reported shores of the pinned schedule, run on a network H with the same root and batches
    let A : ℕ → Finset ℕ := fun k => (range k).biUnion J
    let sched : Network → Finset (Finset ℕ) := fun H =>
      (range (K + 1)).biUnion fun k => (J k \ A k).image fun t =>
        (O ⟨⟨insert r (H.vertices \ (A k ∪ {r})),
          (H.arcs.filter (fun e => e.head ∈ H.vertices \ (A k ∪ {r}))).map
            (fun e => ⟨if e.tail ∈ H.vertices \ (A k ∪ {r}) then e.tail else r, e.head, e.capacity⟩)⟩,
          r, t⟩).shore
    -- run it on G and on G^rev, and reverse the second results back by complementation
    let cands : Finset (Finset ℕ) :=
      sched G ∪ (sched (reverseNetwork G)).image fun Y => G.vertices \ Y
    -- a cheapest candidate exists, and every cheapest candidate is a global minimum cut of G
    (∃ Z ∈ cands, ∀ Y ∈ cands, cut G Z ≤ cut G Y) ∧
    ∀ Z ∈ cands, (∀ Y ∈ cands, cut G Z ≤ cut G Y) → OptimalGlobal G Z := by
  intro A sched cands
  have hRV : (reverseNetwork G).Valid := by
    intro e he
    simp only [reverseNetwork, List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    exact ⟨(hV e' he').2.1, (hV e' he').1, (hV e' he').2.2⟩
  have hRvert : (reverseNetwork G).vertices = G.vertices := rfl
  have F := ChenCapacityTerminals.Exact.Sched.pinned_batches_oracle_correct O hO G hV r hr hn J K hJ hcover
  have Rv := ChenCapacityTerminals.Exact.Sched.pinned_batches_oracle_correct O hO (reverseNetwork G) hRV r
    hr hn J K hJ hcover
  obtain ⟨Zf, hZf, hZfmin⟩ := F.1
  have hZfopt := F.2 Zf hZf hZfmin
  obtain ⟨Zr, hZr, hZrmin⟩ := Rv.1
  have hZropt := Rv.2 Zr hZr hZrmin
  have hcutR : ∀ Y, cut (reverseNetwork G) Y = cut G (G.vertices \ Y) := reverse_cut_complement G hV
  have hZfc : Zf ∈ cands := mem_union_left _ hZf
  have hZrc : G.vertices \ Zr ∈ cands := mem_union_right _ (mem_image_of_mem _ hZr)
  refine ⟨cands.exists_min_image (fun Y => cut G Y) ⟨Zf, hZfc⟩, ?_⟩
  intro Z hZ hZmin
  -- Z is a global side
  have hZside : GlobalSide G Z := by
    rcases mem_union.1 hZ with hZ1 | hZ2
    · have hopt := F.2 Z hZ1 (fun Y hY => hZmin Y (mem_union_left _ hY))
      obtain ⟨hZV, hne, hrZ⟩ := hopt.1
      exact ⟨hZV, hne, fun h => hrZ (h ▸ hr)⟩
    · obtain ⟨Y, hY, rfl⟩ := mem_image.1 hZ2
      have hopt := Rv.2 Y hY (fun Y' hY' => by
        have := hZmin _ (mem_union_right _ (mem_image_of_mem _ hY'))
        rwa [← hcutR, ← hcutR] at this)
      obtain ⟨hYV, ⟨y, hy⟩, hrY⟩ := hopt.1
      rw [hRvert] at hYV
      refine ⟨sdiff_subset, ⟨r, mem_sdiff.2 ⟨hr, hrY⟩⟩, fun h => ?_⟩
      have : y ∈ G.vertices \ Y := by rw [h]; exact hYV hy
      exact (mem_sdiff.1 this).2 hy
  refine ⟨hZside, fun W hW => ?_⟩
  obtain ⟨hWV, hWne, hWneV⟩ := hW
  by_cases hrW : r ∈ W
  · -- the complement of W is a rooted side of the reversal
    have hside : RootSide (reverseNetwork G) r (G.vertices \ W) := by
      refine ⟨by rw [hRvert]; exact sdiff_subset, ?_, fun h => (mem_sdiff.1 h).2 hrW⟩
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
      exact hWneV (Finset.Subset.antisymm hWV h)
    have h1 := hZropt.2 _ hside
    rw [hcutR, hcutR, Finset.sdiff_sdiff_eq_self hWV] at h1
    have h2 := hZmin _ hZrc
    linarith
  · have h1 := hZfopt.2 W ⟨hWV, hWne, hrW⟩
    have h2 := hZmin _ hZfc
    linarith
