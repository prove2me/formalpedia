-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.Oracle.one_oracle_call_per_block
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:46:02.813641+00:00
-- url     : https://prove2.me/submissions/20c8089d-c293-41a7-b363-ce9d2fe53241

import Theorems.hex_04.hex_fc.Thm_ChenCapacityTerminals_Exact_Oracle_block_joint_network_projection
import Theorems.hex_98.hex_c3.Thm_ChenCapacityTerminals_Exact_flowCutAnswer_optimal

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

theorem boc_vert (s t : ℕ) (Gs : List Network) (G : Network) (hG : G ∈ Gs) :
    G.vertices ⊆ (Gs.foldr (fun G U => (⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩ : Network))
      ⟨{s, t}, []⟩).vertices := by
  induction Gs with
  | nil => simp at hG
  | cons a l ihl =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hG with h | h
    · subst h; exact subset_union_left
    · exact (ihl h).trans subset_union_right

theorem boc_st (s t : ℕ) (Gs : List Network) :
    s ∈ (Gs.foldr (fun G U => (⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩ : Network))
      ⟨{s, t}, []⟩).vertices ∧
    t ∈ (Gs.foldr (fun G U => (⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩ : Network))
      ⟨{s, t}, []⟩).vertices := by
  induction Gs with
  | nil => simp
  | cons a l ihl =>
    simp only [List.foldr_cons]
    exact ⟨mem_union_right _ ihl.1, mem_union_right _ ihl.2⟩

theorem boc_arcs (s t : ℕ) (Gs : List Network) (e : Arc)
    (he : e ∈ (Gs.foldr (fun G U => (⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩ : Network))
      ⟨{s, t}, []⟩).arcs) : ∃ G' ∈ Gs, e ∈ G'.arcs := by
  induction Gs with
  | nil => simp at he
  | cons a l ihl =>
    simp only [List.foldr_cons, List.mem_append] at he
    rcases he with he | he
    · exact ⟨a, by simp, he⟩
    · obtain ⟨G', hG', h⟩ := ihl he; exact ⟨G', by simp [hG'], h⟩

theorem solution (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (s t : ℕ) (hst : s ≠ t) (Gs : List Network)
    (hV : ∀ G ∈ Gs, G.Valid)
    (hmem : ∀ G ∈ Gs, s ∈ G.vertices ∧ t ∈ G.vertices)
    (hdisj : Gs.Pairwise fun G G' => G.vertices ∩ G'.vertices = {s, t}) :
    -- one block of queries: disjoint copies glued only at s and at t
    let U : Network := Gs.foldr (fun G U => ⟨G.vertices ∪ U.vertices, G.arcs ++ U.arcs⟩) ⟨{s, t}, []⟩
    -- the single oracle call on the joint network is valid ...
    (⟨U, s, t⟩ : ExactQuery).Valid ∧
    -- ... and its shore answers every query of the block exactly
    ∀ G ∈ Gs, OptimalPair G s t ((O ⟨U, s, t⟩).shore ∩ G.vertices) := by
  intro U
  have hUV : U.Valid := by
    intro e he
    obtain ⟨G', hG', h⟩ := boc_arcs s t Gs e he
    obtain ⟨h1, h2, h3⟩ := hV G' hG' e h
    exact ⟨boc_vert s t Gs G' hG' h1, boc_vert s t Gs G' hG' h2, h3⟩
  have hQ : (⟨U, s, t⟩ : ExactQuery).Valid := ⟨hUV, (boc_st s t Gs).1, (boc_st s t Gs).2, hst⟩
  refine ⟨hQ, ?_⟩
  have hopt : OptimalPair U s t (O ⟨U, s, t⟩).shore := flowCutAnswer_optimal U s t _ _ (hO _ hQ).2
  exact (ChenCapacityTerminals.Exact.Oracle.block_joint_network_projection s t Gs hV hmem hdisj).2 _ hopt
