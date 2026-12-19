-- Prove2me | solution 1 for AutobidInapprox.clause_win_average_noswitch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:58:50.356979+00:00
-- url     : https://prove2.me/submissions/764344c9-752c-4bbc-9328-8cca44e96708

import Mathlib

theorem solution (ε s M : ℝ) (T : ℕ) (x p : ℕ → ℝ)
    (hx1 : ∀ τ ∈ Finset.Icc 1 T, x τ ≤ 1) (hε : 0 ≤ ε)
    (hc : 1 ≤ (1 + s) * (1 + ε) - (1 + ε) / M)
    (h20 : (1 + ε) * T + (1 + ε) / M * ∑ τ ∈ Finset.Icc 1 T, x τ <
      (1 + s) * (∑ τ ∈ Finset.Icc 1 T, p τ + (1 + ε) * ∑ τ ∈ Finset.Icc 1 T, x τ)) :
    (T : ℝ) - (1 + s) * ∑ τ ∈ Finset.Icc 1 T, p τ
        - ((1 + s) * (1 + ε) - (1 + ε) / M - 1) * T ≤ ∑ τ ∈ Finset.Icc 1 T, x τ := by
  set c := (1 + s) * (1 + ε) - (1 + ε) / M with hcdef
  set X := ∑ τ ∈ Finset.Icc 1 T, x τ
  set P := ∑ τ ∈ Finset.Icc 1 T, p τ
  have hXle : X ≤ T := by
    have := Finset.sum_le_sum (fun τ h => hx1 τ h)
    simpa using this
  have h1 : (1 + ε) * (T : ℝ) - (1 + s) * P < c * X := by rw [hcdef]; linarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h2 : (T : ℝ) ≤ (1 + ε) * T := by nlinarith
  have h3 : (c - 1) * X ≤ (c - 1) * T := mul_le_mul_of_nonneg_left hXle (by linarith)
  nlinarith
