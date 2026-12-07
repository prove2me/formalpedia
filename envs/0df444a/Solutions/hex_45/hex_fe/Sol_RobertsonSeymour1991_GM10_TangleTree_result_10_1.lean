-- Prove2me | solution 1 for RobertsonSeymour1991.GM10.TangleTree.result_10_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T13:25:57.184367+00:00
-- url     : https://prove2.me/submissions/393746d7-bab5-402c-9317-cbab3251f76d

import Mathlib
import Definitions.hex_ed.hex_f7.Def_RobertsonSeymour1991_GM10_TangleTree_Hypergraph
import Definitions.hex_82.hex_29.Def_RobertsonSeymour1991_GM10_TangleTree_Tangle
import Definitions.hex_ac.hex_78.Def_RobertsonSeymour1991_GM10_TangleTree_TieBreaker

set_option autoImplicit false

namespace RobertsonSeymour1991.GM10.TangleTree

open RobertsonSeymour1991.GM10.TangleTree.Hypergraph

variable {V E : Type}

lemma sub_eq_iff {G : Hypergraph V E} (A B : G.Sub) :
    A = B ↔ A.verts = B.verts ∧ A.edges = B.edges := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩; exact Sub.ext h1 h2

lemma sep_swap {G : Hypergraph V E} {A B : G.Sub} (h : IsSeparation A B) : IsSeparation B A := by
  obtain ⟨hu, hi⟩ := h
  rw [sub_eq_iff] at hu
  refine ⟨?_, ?_⟩
  · rw [sub_eq_iff]
    exact ⟨by rw [← hu.1]; exact Set.union_comm _ _, by rw [← hu.2]; exact Set.union_comm _ _⟩
  · rw [Set.inter_comm]; exact hi

lemma lam_swap {G : Hypergraph V E} {Λ : Type} [LinearOrder Λ] {lam : G.Sub × G.Sub → Λ}
    (hlam : G.IsTieBreaker lam) {A B : G.Sub} (h : IsSeparation A B) : lam (B, A) = lam (A, B) :=
  (hlam.1 B A A B (sep_swap h) h).2 (Or.inr rfl)

lemma top_of_sep {G : Hypergraph V E} {A B : G.Sub} (h : IsSeparation A B) :
    A.verts ∪ B.verts = Set.univ ∧ A.edges ∪ B.edges = Set.univ := by
  have := h.1; rw [sub_eq_iff] at this; exact this

lemma order_symm {G : Hypergraph V E} (A B : G.Sub) : order A B = order B A := by
  show (A.verts ∩ B.verts).ncard = (B.verts ∩ A.verts).ncard
  rw [Set.inter_comm]

lemma cover3 {G : Hypergraph V E} {𝒯 : Set (G.Sub × G.Sub)}
    (h3 : ∀ p₁ ∈ 𝒯, ∀ p₂ ∈ 𝒯, ∀ p₃ ∈ 𝒯, (p₁.1.union p₂.1).union p₃.1 ≠ Sub.top G)
    {p q r : G.Sub × G.Sub} (hp : p ∈ 𝒯) (hq : q ∈ 𝒯) (hr : r ∈ 𝒯)
    (hv : ∀ x, x ∈ p.1.verts ∨ x ∈ q.1.verts ∨ x ∈ r.1.verts)
    (he : ∀ x, x ∈ p.1.edges ∨ x ∈ q.1.edges ∨ x ∈ r.1.edges) : False := by
  apply h3 p hp q hq r hr
  rw [sub_eq_iff]
  constructor
  · show (p.1.verts ∪ q.1.verts) ∪ r.1.verts = Set.univ
    rw [Set.eq_univ_iff_forall]; intro x; have := hv x
    simp only [Set.mem_union]; tauto
  · show (p.1.edges ∪ q.1.edges) ∪ r.1.edges = Set.univ
    rw [Set.eq_univ_iff_forall]; intro x; have := he x
    simp only [Set.mem_union]; tauto

/-- A piece `C` of `A = C ∪ D` together with `B ∪ D` is a separation. -/
lemma sep_piece {G : Hypergraph V E} {A B C D : G.Sub} (hAB : IsSeparation A B)
    (hCD : C.union D = A) (hdisj : C.edges ∩ D.edges = ∅) : IsSeparation C (B.union D) := by
  have t := top_of_sep hAB
  have hi : A.edges ∩ B.edges = ∅ := hAB.2
  rw [sub_eq_iff] at hCD
  change C.verts ∪ D.verts = A.verts ∧ C.edges ∪ D.edges = A.edges at hCD
  refine ⟨?_, ?_⟩
  · rw [sub_eq_iff]
    constructor
    · show C.verts ∪ (B.verts ∪ D.verts) = Set.univ
      rw [Set.eq_univ_iff_forall]; intro x
      have h1 : x ∈ A.verts ∪ B.verts := by rw [t.1]; trivial
      rw [← hCD.1] at h1
      simp only [Set.mem_union] at h1 ⊢; tauto
    · show C.edges ∪ (B.edges ∪ D.edges) = Set.univ
      rw [Set.eq_univ_iff_forall]; intro x
      have h1 : x ∈ A.edges ∪ B.edges := by rw [t.2]; trivial
      rw [← hCD.2] at h1
      simp only [Set.mem_union] at h1 ⊢; tauto
  · show C.edges ∩ (B.edges ∪ D.edges) = ∅
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨h1, h2 | h2⟩
    · have : x ∈ A.edges ∩ B.edges := ⟨by rw [← hCD.2]; exact Or.inl h1, h2⟩
      rw [hi] at this; exact this
    · have : x ∈ C.edges ∩ D.edges := ⟨h1, h2⟩
      rw [hdisj] at this; exact this

lemma main101 [Finite V] [Finite E] (G : Hypergraph V E)
    (θ₁ θ₂ : ℕ) (𝒯₁ 𝒯₂ : Set (G.Sub × G.Sub))
    (h₁ : G.IsTangle θ₁ 𝒯₁) (h₂ : G.IsTangle θ₂ 𝒯₂) :
    Xor (∃ A B : G.Sub, Hypergraph.IsSeparation A B ∧ Hypergraph.Distinguishes 𝒯₁ 𝒯₂ A B)
      (𝒯₁ ⊆ 𝒯₂ ∨ 𝒯₂ ⊆ 𝒯₁) := by
  obtain ⟨_, hs1, ht1, h31, _⟩ := h₁
  obtain ⟨_, hs2, ht2, h32, _⟩ := h₂
  by_cases hQ : 𝒯₁ ⊆ 𝒯₂ ∨ 𝒯₂ ⊆ 𝒯₁
  · refine Or.inr ⟨hQ, ?_⟩
    rintro ⟨A, B, hs, hd1, hd2⟩
    have t := top_of_sep hs
    have hv : ∀ x, x ∈ (A, B).1.verts ∨ x ∈ (B, A).1.verts ∨ x ∈ (B, A).1.verts := by
      intro x; have : x ∈ A.verts ∪ B.verts := by rw [t.1]; trivial
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    have he : ∀ x, x ∈ (A, B).1.edges ∨ x ∈ (B, A).1.edges ∨ x ∈ (B, A).1.edges := by
      intro x; have : x ∈ A.edges ∪ B.edges := by rw [t.2]; trivial
      rcases this with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    rcases hQ with h | h
    · exact cover3 h32 (h hd1) hd2 hd2 hv he
    · exact cover3 h31 hd1 (h hd2) (h hd2) hv he
  · refine Or.inl ⟨?_, hQ⟩
    push Not at hQ
    obtain ⟨⟨p, hp1, hp2⟩, ⟨q, hq2, hq1⟩⟩ := And.intro (Set.not_subset.1 hQ.1) (Set.not_subset.1 hQ.2)
    rcases le_total θ₁ θ₂ with hθ | hθ
    · obtain ⟨hs, ho⟩ := hs1 p hp1
      rcases ht2 p.1 p.2 hs (lt_of_lt_of_le ho hθ) with h | h
      · exact absurd h hp2
      · exact ⟨p.1, p.2, hs, hp1, h⟩
    · obtain ⟨hs, ho⟩ := hs2 q hq2
      rcases ht1 q.1 q.2 hs (lt_of_lt_of_le ho hθ) with h | h
      · exact absurd h hq1
      · exact ⟨q.2, q.1, sep_swap hs, h, hq2⟩

end RobertsonSeymour1991.GM10.TangleTree

open RobertsonSeymour1991.GM10.TangleTree in
theorem solution {V E : Type} [Finite V] [Finite E] (G : Hypergraph V E)
    (θ₁ θ₂ : ℕ) (𝒯₁ 𝒯₂ : Set (G.Sub × G.Sub))
    (h₁ : G.IsTangle θ₁ 𝒯₁) (h₂ : G.IsTangle θ₂ 𝒯₂) :
    Xor (∃ A B : G.Sub, Hypergraph.IsSeparation A B ∧ Hypergraph.Distinguishes 𝒯₁ 𝒯₂ A B)
      (𝒯₁ ⊆ 𝒯₂ ∨ 𝒯₂ ⊆ 𝒯₁) :=
  main101 G θ₁ θ₂ 𝒯₁ 𝒯₂ h₁ h₂

#print axioms solution
