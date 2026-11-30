-- Prove2me | solution 1 for WatsonPseudodeterminism.MASeparation.LB.protocol_rectangles
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:29:18.4894+00:00
-- url     : https://prove2.me/submissions/f64be7f5-bec1-48f8-b846-e266c289db2a

import Definitions.hex_2a.hex_1d.Def_WatsonPD_LB

open WatsonPseudodeterminism.MASeparation
open WatsonPseudodeterminism.MASeparation.LB

namespace PROTAux

theorem mem_rectPoints {X Y : Type} (R : Rectangle X Y) (p : X × Y) :
    p ∈ rectPoints R ↔ p.1 ∈ R.1 ∧ p.2 ∈ R.2 := by
  unfold rectPoints; simp [Finset.mem_product]

theorem protocol_rectangles_aux {X Y : Type} (P : Protocol X Y) (b : Bool) :
    ∀ R : Rectangle X Y, ∃ L : List (Rectangle X Y), L.length ≤ 2 ^ P.depth ∧
      (∀ Q ∈ L, Subrectangle Q R) ∧
      (∀ Q ∈ L, ∀ p ∈ rectPoints Q, P.eval p.1 p.2 = b) ∧
      L.Pairwise DisjointRectangles ∧
      (∀ p ∈ rectPoints R, P.eval p.1 p.2 = b → ∃ Q ∈ L, p ∈ rectPoints Q) := by
  induction P with
  | leaf b' =>
    intro R
    by_cases hb : b' = b
    · refine ⟨[R], by simp [Protocol.depth], ?_, ?_, by simp, ?_⟩
      · intro Q hQ; simp at hQ; subst hQ; exact fun _ h => h
      · intro Q _ p _; simp [Protocol.eval, hb]
      · intro p hp _; exact ⟨R, by simp, hp⟩
    · refine ⟨[], by simp, by simp, by simp, by simp, ?_⟩
      intro p _ hp; simp [Protocol.eval] at hp; exact absurd hp hb
  | alice bit p q ihp ihq =>
    intro R
    obtain ⟨L0, h0l, h0s, h0e, h0p, h0c⟩ := ihp (R.1.filter (fun x => bit x = false), R.2)
    obtain ⟨L1, h1l, h1s, h1e, h1p, h1c⟩ := ihq (R.1.filter (fun x => bit x = true), R.2)
    refine ⟨L0 ++ L1, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, Protocol.depth]
      have a : 2 ^ p.depth ≤ 2 ^ max p.depth q.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have c : 2 ^ q.depth ≤ 2 ^ max p.depth q.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      rw [pow_add]; omega
    · intro Q hQ x hx
      rcases List.mem_append.1 hQ with h | h
      · have := h0s Q h hx; rw [mem_rectPoints] at this ⊢
        exact ⟨(Finset.mem_filter.1 this.1).1, this.2⟩
      · have := h1s Q h hx; rw [mem_rectPoints] at this ⊢
        exact ⟨(Finset.mem_filter.1 this.1).1, this.2⟩
    · intro Q hQ x hx
      rcases List.mem_append.1 hQ with h | h
      · have hs := h0s Q h hx; rw [mem_rectPoints] at hs
        have hb := (Finset.mem_filter.1 hs.1).2
        simp only [Protocol.eval, hb]; exact h0e Q h x hx
      · have hs := h1s Q h hx; rw [mem_rectPoints] at hs
        have hb := (Finset.mem_filter.1 hs.1).2
        simp only [Protocol.eval, hb]; exact h1e Q h x hx
    · rw [List.pairwise_append]
      refine ⟨h0p, h1p, ?_⟩
      intro Q hQ Q' hQ'
      unfold DisjointRectangles
      rw [Finset.disjoint_left]
      intro x hx hx'
      have a := h0s Q hQ hx; have c := h1s Q' hQ' hx'
      rw [mem_rectPoints] at a c
      have := (Finset.mem_filter.1 a.1).2; have := (Finset.mem_filter.1 c.1).2
      simp_all
    · intro x hx he
      rw [mem_rectPoints] at hx
      cases hb : bit x.1
      · apply (fun h => (let ⟨Q, hQ, hxQ⟩ := h; ⟨Q, List.mem_append_left _ hQ, hxQ⟩) :
          (∃ Q ∈ L0, x ∈ rectPoints Q) → ∃ Q ∈ L0 ++ L1, x ∈ rectPoints Q)
        apply h0c
        · rw [mem_rectPoints]; exact ⟨Finset.mem_filter.2 ⟨hx.1, hb⟩, hx.2⟩
        · simpa [Protocol.eval, hb] using he
      · apply (fun h => (let ⟨Q, hQ, hxQ⟩ := h; ⟨Q, List.mem_append_right _ hQ, hxQ⟩) :
          (∃ Q ∈ L1, x ∈ rectPoints Q) → ∃ Q ∈ L0 ++ L1, x ∈ rectPoints Q)
        apply h1c
        · rw [mem_rectPoints]; exact ⟨Finset.mem_filter.2 ⟨hx.1, hb⟩, hx.2⟩
        · simpa [Protocol.eval, hb] using he
  | bob bit p q ihp ihq =>
    intro R
    obtain ⟨L0, h0l, h0s, h0e, h0p, h0c⟩ := ihp (R.1, R.2.filter (fun y => bit y = false))
    obtain ⟨L1, h1l, h1s, h1e, h1p, h1c⟩ := ihq (R.1, R.2.filter (fun y => bit y = true))
    refine ⟨L0 ++ L1, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, Protocol.depth]
      have a : 2 ^ p.depth ≤ 2 ^ max p.depth q.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have c : 2 ^ q.depth ≤ 2 ^ max p.depth q.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      rw [pow_add]; omega
    · intro Q hQ x hx
      rcases List.mem_append.1 hQ with h | h
      · have := h0s Q h hx; rw [mem_rectPoints] at this ⊢
        exact ⟨this.1, (Finset.mem_filter.1 this.2).1⟩
      · have := h1s Q h hx; rw [mem_rectPoints] at this ⊢
        exact ⟨this.1, (Finset.mem_filter.1 this.2).1⟩
    · intro Q hQ x hx
      rcases List.mem_append.1 hQ with h | h
      · have hs := h0s Q h hx; rw [mem_rectPoints] at hs
        have hb := (Finset.mem_filter.1 hs.2).2
        simp only [Protocol.eval, hb]; exact h0e Q h x hx
      · have hs := h1s Q h hx; rw [mem_rectPoints] at hs
        have hb := (Finset.mem_filter.1 hs.2).2
        simp only [Protocol.eval, hb]; exact h1e Q h x hx
    · rw [List.pairwise_append]
      refine ⟨h0p, h1p, ?_⟩
      intro Q hQ Q' hQ'
      unfold DisjointRectangles
      rw [Finset.disjoint_left]
      intro x hx hx'
      have a := h0s Q hQ hx; have c := h1s Q' hQ' hx'
      rw [mem_rectPoints] at a c
      have := (Finset.mem_filter.1 a.2).2; have := (Finset.mem_filter.1 c.2).2
      simp_all
    · intro x hx he
      rw [mem_rectPoints] at hx
      cases hb : bit x.2
      · apply (fun h => (let ⟨Q, hQ, hxQ⟩ := h; ⟨Q, List.mem_append_left _ hQ, hxQ⟩) :
          (∃ Q ∈ L0, x ∈ rectPoints Q) → ∃ Q ∈ L0 ++ L1, x ∈ rectPoints Q)
        apply h0c
        · rw [mem_rectPoints]; exact ⟨hx.1, Finset.mem_filter.2 ⟨hx.2, hb⟩⟩
        · simpa [Protocol.eval, hb] using he
      · apply (fun h => (let ⟨Q, hQ, hxQ⟩ := h; ⟨Q, List.mem_append_right _ hQ, hxQ⟩) :
          (∃ Q ∈ L1, x ∈ rectPoints Q) → ∃ Q ∈ L0 ++ L1, x ∈ rectPoints Q)
        apply h1c
        · rw [mem_rectPoints]; exact ⟨hx.1, Finset.mem_filter.2 ⟨hx.2, hb⟩⟩
        · simpa [Protocol.eval, hb] using he

end PROTAux

theorem solution {X Y : Type} (P : Protocol X Y) (R : Rectangle X Y) (b : Bool) :
    ∃ L : List (Rectangle X Y), L.length ≤ 2 ^ P.depth ∧
      (∀ Q ∈ L, Subrectangle Q R) ∧
      (∀ Q ∈ L, ∀ p ∈ rectPoints Q, P.eval p.1 p.2 = b) ∧
      L.Pairwise DisjointRectangles ∧
      (∀ p ∈ rectPoints R, P.eval p.1 p.2 = b → ∃ Q ∈ L, p ∈ rectPoints Q) :=
  PROTAux.protocol_rectangles_aux P b R
