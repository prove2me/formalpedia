-- Prove2me | solution 1 for Airr_9X9R25.quot_eps1_no_collapse_from_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:32:24.756181+00:00
-- url     : https://prove2.me/submissions/9b99ba72-194f-4ed2-8737-9d4c0cc16006

import Theorems.hex_54.hex_d6.Thm_Airr_9X9R25_nat_mul_pred_add

open Airr_9X9R25

theorem solution (a k N : Nat) (ha : 1 ≤ a) (hk : 2 * k + 4 < N) :
    (a - 1) * (2 * N - 2 - k) ≠ a * N := by
  intro heq
  rcases Nat.lt_trichotomy a 2 with ha1 | rfl | ha2
  · have ha_eq : a = 1 := by omega
    subst ha_eq
    simp at heq
    omega
  · simp at heq
    omega
  · have hsub : 2 * N - 2 - k = N + (N - 2 - k) := by omega
    have h1 : (a - 1) * (2 * N - 2 - k) = (a - 1) * N + (a - 1) * (N - 2 - k) := by
      rw [hsub, Nat.mul_add]
    have h2 : (a - 1) * N + N = a * N := nat_mul_pred_add a N ha
    have ha2_ge : 2 ≤ a - 1 := by omega
    have hmul : 2 * (N - 2 - k) ≤ (a - 1) * (N - 2 - k) := Nat.mul_le_mul_right (N - 2 - k) ha2_ge
    omega
