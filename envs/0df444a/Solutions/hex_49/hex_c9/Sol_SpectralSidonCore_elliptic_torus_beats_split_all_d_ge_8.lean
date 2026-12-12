-- Prove2me | solution 1 for SpectralSidonCore.elliptic_torus_beats_split_all_d_ge_8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:09:10.856472+00:00
-- url     : https://prove2.me/submissions/3559ff60-1c53-41dd-98be-3fde9b54ef6d

import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore

theorem solution :
    ∀ d : Nat, 8 ≤ d → 2 * d * d * (2 ^ d) < fact d := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 7
    · subst hk
      decide
    · have hk8 : 8 ≤ k := by omega
      have hprev := ih hk8
      have hquad : 4 * (k + 1) ≤ 2 * k * k := by
        have h1 : 8 * k ≤ k * k := Nat.mul_le_mul_right k hk8
        have h2 : 2 * k * k = 2 * (k * k) := Nat.mul_assoc 2 k k
        omega
      have hmul : 4 * (k + 1) * (k + 1) ≤ (2 * k * k) * (k + 1) :=
        Nat.mul_le_mul_right (k + 1) hquad
      have hmul2 : 4 * (k + 1) * (k + 1) * (2 ^ k) ≤ (2 * k * k) * (k + 1) * (2 ^ k) :=
        Nat.mul_le_mul_right (2 ^ k) hmul
      have hstep : 2 * (k + 1) * (k + 1) * (2 ^ (k + 1)) ≤ (k + 1) * (2 * k * k * (2 ^ k)) := by
        have hpow : 2 ^ (k + 1) = (2 ^ k) * 2 := Nat.pow_succ 2 k
        have hlhs : 2 * (k + 1) * (k + 1) * (2 ^ (k + 1)) = 4 * (k + 1) * (k + 1) * (2 ^ k) := by
          rw [hpow]
          have h4 : 2 * 2 = 4 := rfl
          calc 2 * (k + 1) * (k + 1) * (2 ^ k * 2)
              = (2 * 2) * (k + 1) * (k + 1) * (2 ^ k) := by
                simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
            _ = 4 * (k + 1) * (k + 1) * (2 ^ k) := by rw [h4]
        have hrhs : (k + 1) * (2 * k * k * (2 ^ k)) = (2 * k * k) * (k + 1) * (2 ^ k) := by
          simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        rw [hlhs, hrhs]
        exact hmul2
      have hfac : (k + 1) * (2 * k * k * (2 ^ k)) < (k + 1) * fact k :=
        Nat.mul_lt_mul_of_pos_left hprev (by omega)
      change 2 * (k + 1) * (k + 1) * 2 ^ (k + 1) < (k + 1) * fact k
      exact Nat.lt_of_le_of_lt hstep hfac
