-- Prove2me | solution 1 for MindUpload.SplitCut.exactJointHoldoutCut
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-07T09:17:00.209831+00:00
-- url     : https://prove2.me/submissions/42589cbb-7f0d-438e-be50-236a6c7827bf

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Relation
open scoped BigOperators

theorem solution (np nt nw B : ℕ)
    (person : Fin nw → Fin np) (task : Fin nw → Fin nt)
    (cost : Fin nw → ℕ) (locked : Finset (Fin nw))
    (train test : Set (Fin np ⊕ Fin nt)) :
    let l : Fin nw → Fin np ⊕ Fin nt := fun w => Sum.inl (person w)
    let r : Fin nw → Fin np ⊕ Fin nt := fun w => Sum.inr (task w)
    let edges : Finset (Fin nw) → (Fin np ⊕ Fin nt) → (Fin np ⊕ Fin nt) → Prop :=
      fun D u v => ∃ w, w ∉ D ∧ ((u = l w ∧ v = r w) ∨ (u = r w ∧ v = l w))
    (∃ side : (Fin np ⊕ Fin nt) → Bool,
      (∀ u ∈ train, side u = true) ∧ (∀ v ∈ test, side v = false) ∧
      (∀ w ∈ locked, side (l w) = side (r w)) ∧
      (∑ w ∈ Finset.univ.filter (fun w => side (l w) ≠ side (r w)), cost w) ≤ B) ↔
    (∃ D : Finset (Fin nw), Disjoint locked D ∧ (∑ w ∈ D, cost w) ≤ B ∧
      ¬ ∃ u ∈ train, ∃ v ∈ test, Relation.ReflTransGen (edges D) u v) := by
  intro l r edges
  classical
  constructor
  · rintro ⟨side, htr, hte, hlk, hB⟩
    refine ⟨Finset.univ.filter (fun w => side (l w) ≠ side (r w)), ?_, hB, ?_⟩
    · rw [Finset.disjoint_left]
      intro w hw hD
      exact (Finset.mem_filter.1 hD).2 (hlk w hw)
    · rintro ⟨u, hu, v, hv, hp⟩
      have key : ∀ x, Relation.ReflTransGen (edges (Finset.univ.filter (fun w => side (l w) ≠ side (r w)))) u x → side u = side x := by
        intro x hx
        induction hx with
        | refl => rfl
        | tail _ he ih =>
          obtain ⟨w, hw, h⟩ := he
          have hs : side (l w) = side (r w) := by
            by_contra hc
            exact hw (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [ih, h1, h2, hs]
          · rw [ih, h1, h2, hs]
      have := key v hp
      rw [htr u hu, hte v hv] at this
      exact Bool.noConfusion this
  · rintro ⟨D, hdis, hB, hno⟩
    let side : (Fin np ⊕ Fin nt) → Bool := fun v =>
      decide (∃ u ∈ train, Relation.ReflTransGen (edges D) u v)
    have hsame : ∀ w, w ∉ D → side (l w) = side (r w) := by
      intro w hw
      simp only [side, decide_eq_decide]
      constructor
      · rintro ⟨u, hu, hp⟩
        exact ⟨u, hu, hp.tail ⟨w, hw, Or.inl ⟨rfl, rfl⟩⟩⟩
      · rintro ⟨u, hu, hp⟩
        exact ⟨u, hu, hp.tail ⟨w, hw, Or.inr ⟨rfl, rfl⟩⟩⟩
    refine ⟨side, fun u hu => ?_, fun v hv => ?_, fun w hw => ?_, ?_⟩
    · simp only [side, decide_eq_true_eq]
      exact ⟨u, hu, Relation.ReflTransGen.refl⟩
    · simp only [side, decide_eq_false_iff_not]
      rintro ⟨u, hu, hp⟩
      exact hno ⟨u, hu, v, hv, hp⟩
    · exact hsame w (Finset.disjoint_left.1 hdis hw)
    · refine le_trans (Finset.sum_le_sum_of_subset ?_) hB
      intro w hw
      by_contra hc
      exact (Finset.mem_filter.1 hw).2 (hsame w hc)
