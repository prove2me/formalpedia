-- Prove2me | solution 2 for ModPHammingCapacity.exact_p3_permanent_separation_inequality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:57:18.367454+00:00
-- url     : https://prove2.me/submissions/1ead851e-9701-44d0-a74e-07651a82a4d9

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH

open ModPHammingCapacity

theorem solution :
    ∀ n : Nat, 50 ≤ n →
      3 ^ n * (1 + n + n * (n - 1) / 2) ^ 2 < 4 ^ n := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero =>
      have h12 : 3 ^ 12 * 31 ≤ 4 ^ 12 := by decide
      have h48 : (3 ^ 12 * 31) ^ 4 ≤ (4 ^ 12) ^ 4 := Nat.pow_le_pow_left h12 4
      have hl : (3 ^ 12 * 31) ^ 4 = 3 ^ 48 * 31 ^ 4 := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      have hr : (4 ^ 12) ^ 4 = 4 ^ 48 := by rw [← Nat.pow_mul]
      rw [hl, hr] at h48
      have h50 : 3 ^ 48 * (31 ^ 4 * 16) ≤ 4 ^ 50 := by
        have hmul := Nat.mul_le_mul_right 16 h48
        have h450 : 4 ^ 48 * 16 = 4 ^ 50 := by
          have : (16 : Nat) = 4 ^ 2 := rfl
          rw [this, ← Nat.pow_add]
        rw [Nat.mul_assoc, h450] at hmul
        exact hmul
      have hq : 9 * (1 + (50 + 0) + (50 + 0) * (50 + 0 - 1) / 2) ^ 2 < 31 ^ 4 * 16 := by decide
      have hpos : 0 < 3 ^ 48 := Nat.pow_pos (by decide)
      have h350 : 3 ^ (50 + 0) = 3 ^ 48 * 9 := by
        have : (9 : Nat) = 3 ^ 2 := rfl
        rw [this, ← Nat.pow_add]
      calc 3 ^ (50 + 0) * (1 + (50 + 0) + (50 + 0) * (50 + 0 - 1) / 2) ^ 2
          = 3 ^ 48 * (9 * (1 + (50 + 0) + (50 + 0) * (50 + 0 - 1) / 2) ^ 2) := by
              rw [h350, Nat.mul_assoc]
        _ < 3 ^ 48 * (31 ^ 4 * 16) := Nat.mul_lt_mul_of_pos_left hq hpos
        _ ≤ 4 ^ 50 := h50
  | succ k ih =>
      let n0 := 50 + k
      have hn0 : 50 ≤ n0 := Nat.le_add_right 50 k
      have ih' : 3 ^ n0 * (1 + n0 + n0 * (n0 - 1) / 2) ^ 2 < 4 ^ n0 := ih hn0
      let q0 := 1 + n0 + n0 * (n0 - 1) / 2
      let q1 := 1 + (n0 + 1) + (n0 + 1) * ((n0 + 1) - 1) / 2
      have hq_ratio : 3 * q1 ^ 2 ≤ 4 * q0 ^ 2 := by
        have hmul_even : ∀ a : Nat, (a * (a - 1)) % 2 = 0 := by
          intro a
          by_cases ha : a % 2 = 0
          · rw [Nat.mul_mod, ha, Nat.zero_mul, Nat.zero_mod]
          · have ha1 : (a - 1) % 2 = 0 := by omega
            rw [Nat.mul_mod, ha1, Nat.mul_zero, Nat.zero_mod]
        have hlin : 10 * q1 ≤ 11 * q0 := by
          have heq0 : 2 * q0 = 2 + 2 * n0 + n0 * (n0 - 1) := by
            have hpar := hmul_even n0
            have hdiv := Nat.div_add_mod (n0 * (n0 - 1)) 2
            rw [hpar, Nat.add_zero] at hdiv
            show 2 * (1 + n0 + n0 * (n0 - 1) / 2) = 2 + 2 * n0 + n0 * (n0 - 1)
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, hdiv]
          have heq1 : 2 * q1 = 2 + 2 * (n0 + 1) + (n0 + 1) * n0 := by
            have hpar := hmul_even (n0 + 1)
            have hdiv := Nat.div_add_mod ((n0 + 1) * ((n0 + 1) - 1)) 2
            rw [hpar, Nat.add_zero] at hdiv
            have hsub : (n0 + 1) - 1 = n0 := by omega
            rw [hsub] at hdiv
            show 2 * (1 + (n0 + 1) + (n0 + 1) * ((n0 + 1) - 1) / 2) = 2 + 2 * (n0 + 1) + (n0 + 1) * n0
            rw [hsub, Nat.mul_add, Nat.mul_add, Nat.mul_one, hdiv]
          have h2 : n0 * (n0 - 1) + n0 = n0 * n0 := by
            have hstep : (n0 - 1) + 1 = n0 := by omega
            calc n0 * (n0 - 1) + n0
                = n0 * (n0 - 1) + n0 * 1 := by rw [Nat.mul_one]
              _ = n0 * ((n0 - 1) + 1) := (Nat.mul_add ..).symm
              _ = n0 * n0 := by rw [hstep]
          have h3 : (n0 + 1) * n0 = n0 * n0 + n0 := by
            rw [Nat.add_mul, Nat.one_mul]
          have hsq : 19 * n0 + 18 ≤ n0 * n0 := by
            have hge : 50 * n0 ≤ n0 * n0 := Nat.mul_le_mul_right n0 hn0
            omega
          omega
        have hsq2 : (10 * q1) * (10 * q1) ≤ (11 * q0) * (11 * q0) := Nat.mul_le_mul hlin hlin
        have hmul_sq : ∀ c x : Nat, (c * x) * (c * x) = (c * c) * x ^ 2 := by
          intro c x
          rw [Nat.pow_two]
          calc (c * x) * (c * x) = c * (x * (c * x)) := Nat.mul_assoc ..
            _ = c * ((c * x) * x) := by rw [Nat.mul_comm x (c * x)]
            _ = c * (c * (x * x)) := by rw [Nat.mul_assoc c x x]
            _ = (c * c) * (x * x) := (Nat.mul_assoc ..).symm
        rw [hmul_sq 10 q1, hmul_sq 11 q0] at hsq2
        omega
      have hpow3 : 3 ^ (50 + (k + 1)) = 3 ^ n0 * 3 := by
        have : 50 + (k + 1) = n0 + 1 := by omega
        rw [this, Nat.pow_succ]
      have hpow4 : 4 ^ (50 + (k + 1)) = 4 ^ n0 * 4 := by
        have : 50 + (k + 1) = n0 + 1 := by omega
        rw [this, Nat.pow_succ]
      change 3 ^ (50 + (k + 1)) * q1 ^ 2 < 4 ^ (50 + (k + 1))
      rw [hpow3, hpow4]
      calc 3 ^ n0 * 3 * q1 ^ 2
          = 3 ^ n0 * (3 * q1 ^ 2) := Nat.mul_assoc ..
        _ ≤ 3 ^ n0 * (4 * q0 ^ 2) := Nat.mul_le_mul_left _ hq_ratio
        _ = (3 ^ n0 * q0 ^ 2) * 4 := by
            rw [Nat.mul_comm 4 (q0 ^ 2), ← Nat.mul_assoc]
        _ < 4 ^ n0 * 4 := Nat.mul_lt_mul_of_pos_right ih' (by decide)
