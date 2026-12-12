-- Prove2me | solution 1 for MindUpload.DuplicateAudit.exactDeduplicatedFavorableCount
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:34:11.043016+00:00
-- url     : https://prove2.me/submissions/d6ffa370-2d4c-4cbc-a4b1-04057ad031f4

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

lemma aux (R : ℕ) (hR : 1 ≤ R) : ∀ n S : ℕ, n ≤ S → S ≤ n * R →
    ∃ l : List ℕ, l.length = n ∧ l.sum = S ∧ ∀ m ∈ l, 1 ≤ m ∧ m ≤ R := by
  intro n
  induction n with
  | zero => intro S h1 h2; exact ⟨[], by simp, by simp at h2 ⊢; omega, by simp⟩
  | succ n ih =>
    intro S h1 h2
    have e : (n+1) * R = n * R + R := by ring
    rw [e] at h2
    by_cases h : R ≤ S - n
    · obtain ⟨l, hl, hs, hm⟩ := ih (S - R) (by omega) (by omega)
      refine ⟨R :: l, by simp [hl], by simp [hs]; omega, ?_⟩
      intro m hm'
      simp at hm'
      rcases hm' with rfl | hm'
      · exact ⟨hR, le_refl _⟩
      · exact hm m hm'
    · obtain ⟨l, hl, hs, hm⟩ := ih n le_rfl (by nlinarith)
      refine ⟨(S - n) :: l, by simp [hl], by simp [hs]; omega, ?_⟩
      intro m hm'
      simp at hm'
      rcases hm' with rfl | hm'
      · omega
      · exact hm m hm'


theorem solution
    (U P N R K : ℕ) (hR : 1 ≤ R) :
    (∃ pos neg : List ℕ, pos.length = K ∧ pos.length + neg.length = U ∧
      pos.sum = P ∧ neg.sum = N ∧
      (∀ m ∈ pos, 1 ≤ m ∧ m ≤ R) ∧
      (∀ m ∈ neg, 1 ≤ m ∧ m ≤ R)) ↔
    K ≤ U ∧ K ≤ P ∧ U-K ≤ N ∧ P ≤ K*R ∧ N ≤ (U-K)*R := by
  have bnd : ∀ l : List ℕ, (∀ m ∈ l, 1 ≤ m ∧ m ≤ R) → l.length ≤ l.sum ∧ l.sum ≤ l.length * R := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      intro h
      have := ih (fun m hm => h m (by simp [hm]))
      have ha := h a (by simp)
      simp only [List.length_cons, List.sum_cons]
      have e : (t.length + 1) * R = t.length * R + R := by ring
      rw [e]; omega
  constructor
  · rintro ⟨pos, neg, h1, h2, h3, h4, h5, h6⟩
    have b1 := bnd pos h5
    have b2 := bnd neg h6
    have : neg.length = U - K := by omega
    rw [h1, h3] at b1
    rw [this, h4] at b2
    omega
  · rintro ⟨a, b, c, d, e⟩
    obtain ⟨p, hp1, hp2, hp3⟩ := aux R hR K P b d
    obtain ⟨q, hq1, hq2, hq3⟩ := aux R hR (U-K) N c e
    exact ⟨p, q, hp1, by omega, hp2, hq2, hp3, hq3⟩

