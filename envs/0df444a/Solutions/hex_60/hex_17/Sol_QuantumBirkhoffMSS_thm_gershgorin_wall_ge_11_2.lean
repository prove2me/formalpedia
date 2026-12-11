-- Prove2me | solution 2 for QuantumBirkhoffMSS.thm_gershgorin_wall_ge_11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:44:24.791838+00:00
-- url     : https://prove2.me/submissions/805fa507-ceba-4156-8909-f573062b0307

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (n : Int) (hn : 11 ≤ n) :
    (4 * n - 6) * (4 * n - 6) - 4 * (n - 2) * (4 * n - 6) - n * (n - 4) < 0 := by
  have hid : (4 * n - 6) * (4 * n - 6) - 4 * (n - 2) * (4 * n - 6) - n * (n - 4) =
      24 - (n - 6) * (n - 6) := by
    have h1 : (4 * n - 6) * (4 * n - 6) = 16 * (n * n) - 48 * n + 36 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have a1 : (4 * n) * (4 * n) = 16 * (n * n) := by
        rw [Int.mul_assoc 4 n (4 * n), Int.mul_comm n (4 * n), Int.mul_assoc 4 n n,
            ← Int.mul_assoc 4 4 (n * n)]; rfl
      rw [a1]; omega
    have h2 : 4 * (n - 2) * (4 * n - 6) = 16 * (n * n) - 56 * n + 48 := by
      have hm : (n - 2) * (4 * n - 6) = 4 * (n * n) - 14 * n + 12 := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have a1 : n * (4 * n) = 4 * (n * n) := by rw [Int.mul_comm, Int.mul_assoc]
        rw [a1]; omega
      rw [Int.mul_assoc, hm]; omega
    have h3 : n * (n - 4) = n * n - 4 * n := by rw [Int.mul_sub, Int.mul_comm n 4]
    have h4 : (n - 6) * (n - 6) = n * n - 12 * n + 36 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm n 6]; omega
    rw [h1, h2, h3, h4]; omega
  rw [hid]
  have hsq : 25 ≤ (n - 6) * (n - 6) := by
    have h5 : 5 ≤ n - 6 := by omega
    calc (25 : Int) = 5 * 5 := by decide
      _ ≤ (n - 6) * (n - 6) := Int.mul_le_mul h5 h5 (by decide) (by omega)
  omega
