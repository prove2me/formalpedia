-- Prove2me | solution 1 for Noba2021.Bridges.alternatingHalfOpenCover
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:53:42.334948+00:00
-- url     : https://prove2.me/submissions/bad8d90f-0eb4-41bd-aa83-9ec65e8e5fdb

import Mathlib
open MeasureTheory Set Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (U D : ℕ → WithTop ℝ≥0)
    (h : ∀ i, U i ≤ D i ∧ D i ≤ U (i+1))
    (hf : ∀ u : ℝ≥0, ∃ i, (u:WithTop ℝ≥0)<U i) :
    let A (i : ℕ) := {u : ℝ≥0 | U i≤u ∧ (u:WithTop ℝ≥0)<D i}
    let B (i : ℕ) := {u : ℝ≥0 | D i≤u ∧ (u:WithTop ℝ≥0)<U (i+1)}
    let E := {u : ℝ≥0 | (u:WithTop ℝ≥0)<U 0}
    E ∪ (⋃ i, A i) ∪ (⋃ i, B i)=univ ∧
    Pairwise (Disjoint on A) ∧ Pairwise (Disjoint on B) := by
  dsimp only
  let A (i : ℕ) := {u : ℝ≥0 | U i≤u ∧ (u:WithTop ℝ≥0)<D i}
  let B (i : ℕ) := {u : ℝ≥0 | D i≤u ∧ (u:WithTop ℝ≥0)<U (i+1)}
  let E := {u : ℝ≥0 | (u:WithTop ℝ≥0)<U 0}
  classical
  have hU : Monotone U := monotone_nat_of_le_succ (fun i => (h i).1.trans (h i).2)
  have hD : Monotone D :=
    monotone_nat_of_le_succ (fun i => (h i).2.trans (h (i+1)).1)
  change E ∪ (⋃ i, A i) ∪ (⋃ i, B i)=univ ∧
    Pairwise (Disjoint on A) ∧ Pairwise (Disjoint on B)
  refine ⟨eq_univ_of_forall (fun u => ?_),?_,?_⟩
  · have H := Nat.find_spec (hf u)
    rcases hn : Nat.find (hf u) with _|i
    · have h₀ : u ∈ E := by change (u:WithTop ℝ≥0)<U 0; simpa only [hn] using H
      exact Or.inl (Or.inl h₀)
    · have h₀ : U i ≤ (u:WithTop ℝ≥0) :=
        le_of_not_gt (Nat.find_min (hf u) (by omega))
      have h₁ : (u:WithTop ℝ≥0)<U (i+1) := by simpa only [hn] using H
      rcases lt_or_ge (u:WithTop ℝ≥0) (D i) with h₂|h₂
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,h₀,h₂⟩))
      · exact Or.inr (mem_iUnion.mpr ⟨i,h₂,h₁⟩)
  · intro i j hij
    apply disjoint_left.mpr
    intro u hu hv
    rcases lt_or_gt_of_ne hij with h₁|h₁
    · have H : D i≤U j := (h i).2.trans (hU (by omega))
      exact hu.2.not_ge (H.trans hv.1)
    · have H : D j≤U i := (h j).2.trans (hU (by omega))
      exact hv.2.not_ge (H.trans hu.1)
  · intro i j hij
    apply disjoint_left.mpr
    intro u hu hv
    rcases lt_or_gt_of_ne hij with h₁|h₁
    · have H : U (i+1)≤D j := (h (i+1)).1.trans (hD (by omega))
      exact hu.2.not_ge (H.trans hv.1)
    · have H : U (j+1)≤D i := (h (j+1)).1.trans (hD (by omega))
      exact hv.2.not_ge (H.trans hu.1)
