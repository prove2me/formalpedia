-- Prove2me | solution 1 for Ilic2026.line_degree
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T23:55:53.68622+00:00
-- url     : https://prove2.me/submissions/62ea51d5-52cd-462b-800b-8623e14ff4e9

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

open SimpleGraph

namespace Ilic2026

theorem line_degree_proof {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeSet) (u v : V) (he : (e : Sym2 V) = s(u, v)) :
    dg G.lineGraph e = dg G u + dg G v - 2 := by
  classical
  classical
  -- adjacency u v
  have hadj : G.Adj u v := by
    have h := e.2
    rw [he] at h
    exact (G.mem_edgeSet).mp h
  have hne : u ≠ v := G.ne_of_adj hadj
  -- incidence sets in Sym2 V
  set A : Set (Sym2 V) := G.incidenceSet u with hA
  set B : Set (Sym2 V) := G.incidenceSet v with hB
  have hfinA : A.Finite := Set.toFinite _
  have hfinB : B.Finite := Set.toFinite _
  -- s(u,v) ∈ A ∩ B
  have hmemA : s(u, v) ∈ A := by
    rw [hA]; exact ⟨by rw [G.mem_edgeSet]; exact hadj, Sym2.mem_mk_left u v⟩
  have hmemB : s(u, v) ∈ B := by
    rw [hB]; exact ⟨by rw [G.mem_edgeSet]; exact hadj, Sym2.mem_mk_right u v⟩
  have hinter : A ∩ B = {s(u, v)} := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hyA, hyB⟩
      rw [hA] at hyA; rw [hB] at hyB
      obtain ⟨hyedge, hyu⟩ := hyA
      obtain ⟨-, hyv⟩ := hyB
      obtain ⟨a, b, rfl⟩ : ∃ a b, y = s(a, b) := by
        induction y using Sym2.inductionOn with | _ a b => exact ⟨a, b, rfl⟩
      rw [Sym2.mem_iff] at hyu hyv
      rcases hyu with rfl | rfl <;> rcases hyv with rfl | rfl
      · exact absurd rfl hne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne
    · rintro rfl
      exact ⟨hmemA, hmemB⟩
  -- cards of incidence sets = neighbour cards (as ncard)
  have hcardA : A.ncard = (G.neighborSet u).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (G.incidenceSetEquivNeighborSet u)
  have hcardB : B.ncard = (G.neighborSet v).ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (G.incidenceSetEquivNeighborSet v)
  -- union card
  have hunion : (A ∪ B).ncard + 1 = A.ncard + B.ncard := by
    have h := Set.ncard_union_add_ncard_inter A B hfinA hfinB
    rw [hinter, Set.ncard_singleton] at h
    exact h
  have hmemU : s(u, v) ∈ A ∪ B := Set.mem_union_left _ hmemA
  have hfinU : (A ∪ B).Finite := hfinA.union hfinB
  have hT : ((A ∪ B) \ {s(u, v)}).ncard + 1 = (A ∪ B).ncard :=
    Set.ncard_sdiff_singleton_add_one hmemU hfinU
  -- the line-graph neighbour set, mapped to Sym2, is (A ∪ B) \ {s(u,v)}
  have himage : Subtype.val '' (G.lineGraph.neighborSet e) = (A ∪ B) \ {s(u, v)} := by
    ext y
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [mem_neighborSet, lineGraph_adj_iff_exists] at hf
      obtain ⟨hfne, w, hw1, hw2⟩ := hf
      have hfe : (f : Sym2 V) ≠ s(u, v) := by
        intro hcon
        apply hfne
        exact Subtype.ext (by rw [he, hcon])
      have hw : w = u ∨ w = v := by
        rw [he] at hw1
        exact (Sym2.mem_iff).mp hw1
      constructor
      · rcases hw with rfl | rfl
        · exact Set.mem_union_left _ ⟨f.2, hw2⟩
        · exact Set.mem_union_right _ ⟨f.2, hw2⟩
      · exact hfe
    · rintro ⟨hyU, hyne⟩
      have hyedge : y ∈ G.edgeSet := by
        rcases hyU with hy | hy
        · exact hy.1
        · exact hy.1
      refine ⟨⟨y, hyedge⟩, ?_, rfl⟩
      rw [mem_neighborSet, lineGraph_adj_iff_exists]
      constructor
      · intro hcon
        apply hyne
        have := congrArg Subtype.val hcon
        simp only [] at this
        rw [← he]; exact this.symm
      · rcases hyU with hy | hy
        · refine ⟨u, ?_, hy.2⟩
          rw [he]; exact Sym2.mem_mk_left u v
        · refine ⟨v, ?_, hy.2⟩
          rw [he]; exact Sym2.mem_mk_right u v
  have hlinecard : (G.lineGraph.neighborSet e).ncard = ((A ∪ B) \ {s(u, v)}).ncard := by
    rw [← himage, Subtype.val_injective.injOn.ncard_image]
  -- assemble in ℕ
  have hnat : (G.lineGraph.neighborSet e).ncard + 2
      = (G.neighborSet u).ncard + (G.neighborSet v).ncard := by omega
  -- cast to ℝ: dg is Nat.card of neighbour set = ncard
  have hcast : ((G.lineGraph.neighborSet e).ncard : ℝ) + 2
      = ((G.neighborSet u).ncard : ℝ) + ((G.neighborSet v).ncard : ℝ) := by exact_mod_cast hnat
  unfold dg
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  linarith

end Ilic2026

/-- DEPTH-0 top-level solution (exact-bridge target: Ilic2026.line_degree). -/
theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : G.edgeSet) (u v : V) (he : (e : Sym2 V) = s(u, v)) :
    Ilic2026.dg G.lineGraph e = Ilic2026.dg G u + Ilic2026.dg G v - 2 :=
  Ilic2026.line_degree_proof G e u v he
