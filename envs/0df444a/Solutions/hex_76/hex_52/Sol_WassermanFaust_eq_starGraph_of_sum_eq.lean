-- Prove2me | solution 1 for WassermanFaust.eq_starGraph_of_sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:09:35.530694+00:00
-- url     : https://prove2.me/submissions/1f5aaba9-52e4-4915-b00c-4271bc1d5322

import Mathlib
import Definitions.hex_f1.hex_a5.Def_WF_Centralization

section
open Finset SimpleGraph

namespace WassermanFaust

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [Nonempty V] in
/-- `∑ᵢ [d(n*) - d(nᵢ)] + 2L = g · d(n*)`, where `L` is the number of lines. -/
lemma degreeSpread_add_two_mul_card_edges :
    degreeSpread G + 2 * #G.edgeFinset = Fintype.card V * G.maxDegree := by
  rw [degreeSpread, ← sum_degrees_eq_twice_card_edges, ← sum_add_distrib]
  rw [sum_congr rfl fun v _ => Nat.sub_add_cancel (G.degree_le_maxDegree v), sum_const,
    card_univ, smul_eq_mul]

/-- A graph has at least as many lines as its largest degree. -/
lemma maxDegree_le_card_edges : G.maxDegree ≤ #G.edgeFinset := by
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  rw [hr, ← card_incidenceFinset_eq_degree]
  exact card_le_card (G.incidenceFinset_subset r)

lemma maxDegree_starGraph (r : V) : (starGraph r).maxDegree = Fintype.card V - 1 := by
  have h1 := (starGraph r).maxDegree_lt_card_verts
  have h2 := (starGraph r).degree_le_maxDegree r
  rw [degree_starGraph_center] at h2
  omega

/-- The star attains Freeman's bound. -/
theorem sum_maxDegree_sub_degree_starGraph (r : V) :
    degreeSpread (starGraph r) = (Fintype.card V - 1) * (Fintype.card V - 2) := by
  rw [degreeSpread, maxDegree_starGraph, ← add_sum_erase _ _ (mem_univ r),
    degree_starGraph_center, Nat.sub_self, zero_add,
    sum_congr rfl fun v hv => by rw [degree_starGraph_of_ne_center (ne_of_mem_erase hv)],
    sum_const, card_erase_of_mem (mem_univ r), card_univ, smul_eq_mul, Nat.sub_sub]

lemma card_edges_starGraph (r : V) : #(starGraph r).edgeFinset = Fintype.card V - 1 := by
  have h1 := degreeSpread_add_two_mul_card_edges (starGraph r)
  rw [sum_maxDegree_sub_degree_starGraph, maxDegree_starGraph] at h1
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hg | hg
  · have : Fintype.card V = 1 := by have := Fintype.card_pos (α := V); omega
    rw [this] at h1 ⊢; omega
  · obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 2 := ⟨_, (Nat.sub_add_cancel hg).symm⟩
    rw [hn] at h1 ⊢
    simp only [show n + 2 - 1 = n + 1 by omega, Nat.add_sub_cancel] at h1 ⊢
    nlinarith

end WassermanFaust
end

open Finset SimpleGraph
open WassermanFaust
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
theorem solution (hg : 3 ≤ Fintype.card V)
    (h : degreeSpread G = (Fintype.card V - 1) * (Fintype.card V - 2)) :
    ∃ r, G = starGraph r := by
  have h1 := degreeSpread_add_two_mul_card_edges G
  have h2 := maxDegree_le_card_edges G
  have h3 := G.maxDegree_lt_card_verts
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 3 := ⟨_, (Nat.sub_add_cancel hg).symm⟩
  rw [hn] at h1 h3 h
  simp only [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega] at h
  -- the extreme case forces `d(n*) = g - 1` and `L = d(n*)`
  have hΔ : G.maxDegree = n + 2 := by nlinarith
  have hL : #G.edgeFinset = n + 2 := by nlinarith
  obtain ⟨r, hr⟩ := G.exists_maximal_degree_vertex
  refine ⟨r, ?_⟩
  -- `r` is adjacent to every other node
  have hnbr : G.neighborFinset r = univ.erase r := by
    refine eq_of_subset_of_card_le (fun w hw => mem_erase.mpr
      ⟨((G.mem_neighborFinset r w).mp hw).ne.symm, mem_univ w⟩) ?_
    rw [card_neighborFinset_eq_degree, ← hr, hΔ, card_erase_of_mem (mem_univ r), card_univ, hn]
    omega
  have hle : starGraph r ≤ G := by
    intro x y hxy
    rcases starGraph_adj.mp hxy with ⟨hne, rfl | rfl⟩
    · have : y ∈ G.neighborFinset x := by rw [hnbr]; exact mem_erase.mpr ⟨hne.symm, mem_univ y⟩
      exact (G.mem_neighborFinset x y).mp this
    · have : x ∈ G.neighborFinset y := by rw [hnbr]; exact mem_erase.mpr ⟨hne, mem_univ x⟩
      exact ((G.mem_neighborFinset y x).mp this).symm
  -- and both graphs have `g - 1` lines
  have hsub : (starGraph r).edgeFinset ⊆ G.edgeFinset := edgeFinset_subset_edgeFinset.mpr hle
  have heq := eq_of_subset_of_card_le hsub (by rw [hL, card_edges_starGraph, hn]; omega)
  exact (edgeFinset_inj.mp heq).symm
