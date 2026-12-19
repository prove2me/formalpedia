-- Prove2me | solution 1 for AutobidInapprox.and_gadget_composition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:55:50.242009+00:00
-- url     : https://prove2.me/submissions/4586ad75-c7f6-40bd-972e-34ef5a3e6153

import Mathlib

theorem solution (ε' M m m' n o : ℝ) (hε : 0 < ε') (hM : 1 + 6 * ε' < M)
    (hnand : (m = M ∧ m' = M → 1 ≤ n ∧ n ≤ 1 + 3 * ε') ∧ (¬ (m = M ∧ m' = M) → n = M))
    (hnot : (n = M → 1 ≤ o ∧ o ≤ 1 + 2 * (3 * ε')) ∧ (n ≠ M → o = M)) :
    (m = M ∧ m' = M → o = M) ∧ (¬ (m = M ∧ m' = M) → 1 ≤ o ∧ o ≤ 1 + 6 * ε') ∧
    (o = M ↔ m = M ∧ m' = M) := by
  have h1 : m = M ∧ m' = M → o = M := by
    intro h
    have hn := (hnand.1 h).2
    exact hnot.2 (by intro hnM; rw [hnM] at hn; linarith)
  have h2 : ¬ (m = M ∧ m' = M) → 1 ≤ o ∧ o ≤ 1 + 6 * ε' := by
    intro h
    have := hnot.1 (hnand.2 h)
    exact ⟨this.1, by linarith [this.2]⟩
  refine ⟨h1, h2, ⟨fun ho => ?_, h1⟩⟩
  by_contra h
  have := (h2 h).2
  rw [ho] at this
  linarith
