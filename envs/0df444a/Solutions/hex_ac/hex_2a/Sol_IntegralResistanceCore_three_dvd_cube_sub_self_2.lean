-- Prove2me | solution 2 for IntegralResistanceCore.three_dvd_cube_sub_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:13:17.100069+00:00
-- url     : https://prove2.me/submissions/3ab881e2-1e73-42ca-8ebb-a01291b48f2c

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (N : Nat) (hN : 1 ≤ N) :
    3 ∣ N * (N * N - 1) := by
  have hfac : N * (N * N - 1) = (N - 1) * N * (N + 1) := by
    rcases N with _ | k; · omega
    have h1 : (k + 1) * (k + 1) - 1 = k * (k + 2) := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      omega
    have h2 : k + 1 - 1 = k := by omega
    rw [h1, h2]
    rw [Nat.mul_comm (k + 1) (k * (k + 2)), Nat.mul_assoc k (k + 2) (k + 1),
        Nat.mul_comm (k + 2) (k + 1), ← Nat.mul_assoc]
  rw [hfac]
  have hmod : (N - 1) % 3 = 0 ∨ N % 3 = 0 ∨ (N + 1) % 3 = 0 := by omega
  rcases hmod with h0 | h1 | h2
  · have hd : 3 ∣ (N - 1) := Nat.dvd_of_mod_eq_zero h0
    exact Nat.dvd_trans hd (Nat.dvd_trans (Nat.dvd_mul_right _ N) (Nat.dvd_mul_right _ (N + 1)))
  · have hd : 3 ∣ N := Nat.dvd_of_mod_eq_zero h1
    exact Nat.dvd_trans hd (Nat.dvd_trans (Nat.dvd_mul_left N (N - 1)) (Nat.dvd_mul_right _ (N + 1)))
  · have hd : 3 ∣ (N + 1) := Nat.dvd_of_mod_eq_zero h2
    exact Nat.dvd_trans hd (Nat.dvd_mul_left (N + 1) ((N - 1) * N))
