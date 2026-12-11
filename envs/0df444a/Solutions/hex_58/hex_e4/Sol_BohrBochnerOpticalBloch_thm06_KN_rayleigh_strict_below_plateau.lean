-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm06_KN_rayleigh_strict_below_plateau
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:36:07.34673+00:00
-- url     : https://prove2.me/submissions/8d3e6d8a-55a9-4e91-a204-7fb70e6a0c43

import Mathlib

theorem solution (N p q : Int)
    (hN : 2 <= N) (hp : 0 <= p) (hq : 0 < q) (hlt : p < q) :
    let num := N * (N * N - N + 3) * q * q + 2 * N * (N - 1) * p * q + (N + 2) * p * p -
               (N * N + 2) * (N * q * q + p * q)
    num = (p - q) * ((N + 2) * p + N * (N - 1) * q) /\ num < 0 := by
  intro num
  have h : num = (p - q) * ((N + 2) * p + N * (N - 1) * q) := by simp only [num]; ring
  refine ⟨h, ?_⟩
  rw [h]
  have h1 : p - q < 0 := by linarith
  have h2 : 0 < (N + 2) * p + N * (N - 1) * q := by
    have : 0 < N * (N - 1) * q := by
      have : 0 < N * (N - 1) := by nlinarith
      positivity
    nlinarith
  exact mul_neg_of_neg_of_pos h1 h2
