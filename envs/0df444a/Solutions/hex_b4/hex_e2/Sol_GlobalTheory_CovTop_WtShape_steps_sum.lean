-- Prove2me | solution 1 for GlobalTheory.CovTop.WtShape.steps_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T22:21:56.524678+00:00
-- url     : https://prove2.me/submissions/2f7eac9b-35e6-4cd9-a0d3-6b428a66d8fc

import Mathlib
theorem solution (s : ℕ → ℝ) (lo r : ℕ) (G : ℝ) (hs : ∀ i, lo ≤ i → i + 1 < r → G ≤ s i - s (i + 1)) (i : ℕ) (hi : lo ≤ i) :
    ∀ l, i ≤ l → l < r → ((l : ℝ) - i) * G ≤ s i - s l := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base => intro _; simp
  | succ n hn ih =>
    intro hlt
    have h1 := ih (by omega)
    have h2 := hs n (by omega) hlt
    push_cast
    nlinarith
