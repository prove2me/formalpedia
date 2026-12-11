-- Prove2me | solution 2 for QuantumBirkhoffMSS.thm_trivial_mode_pos_all_n
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:42:32.8002+00:00
-- url     : https://prove2.me/submissions/e61a80d9-cdda-4345-93cf-e0d8904eeb8f

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ
import Theorems.hex_04.hex_a8.Thm_QuantumBirkhoffMSS_int_sq_nonneg

open QuantumBirkhoffMSS

theorem solution (n x : Int) (hn : 4 ≤ n) :
    0 < n * (n * (x * x) - 4 * (n - 1) * x + (n - 1) * (n - 1) + 1) := by
  have hid : 4 * (n * (n * (x * x) - 4 * (n - 1) * x + (n - 1) * (n - 1) + 1)) =
      (2 * (n * x) - 4 * (n - 1)) * (2 * (n * x) - 4 * (n - 1)) +
      4 * ((n - 4) * ((n - 1) * (n - 1)) + n) := by
    have hL : n * (n * (x * x) - 4 * (n - 1) * x + (n - 1) * (n - 1) + 1) =
        (n * x) * (n * x) - 4 * ((n * x) * (n - 1)) + n * ((n - 1) * (n - 1)) + n := by
      rw [Int.mul_add, Int.mul_add, Int.mul_sub, Int.mul_one]
      have a1 : n * (n * (x * x)) = (n * x) * (n * x) := by
        calc n * (n * (x * x))
            = n * ((n * x) * x) := by rw [Int.mul_assoc n x x]
          _ = n * (x * (n * x)) := by rw [Int.mul_comm (n * x) x]
          _ = (n * x) * (n * x) := by rw [← Int.mul_assoc n x (n * x)]
      have a2 : n * (4 * (n - 1) * x) = 4 * ((n * x) * (n - 1)) := by
        calc n * (4 * (n - 1) * x)
            = n * (4 * ((n - 1) * x)) := by rw [Int.mul_assoc 4 (n - 1) x]
          _ = (4 * ((n - 1) * x)) * n := by rw [Int.mul_comm]
          _ = 4 * (((n - 1) * x) * n) := by rw [Int.mul_assoc]
          _ = 4 * (n * ((n - 1) * x)) := by rw [Int.mul_comm ((n - 1) * x) n]
          _ = 4 * (n * (x * (n - 1))) := by rw [Int.mul_comm (n - 1) x]
          _ = 4 * ((n * x) * (n - 1)) := by rw [← Int.mul_assoc n x (n - 1)]
      rw [a1, a2]
    rw [hL]
    generalize hu : (n * x) = u
    generalize hv : (n - 1) = v
    have hsq : (2 * u - 4 * v) * (2 * u - 4 * v) =
        4 * (u * u) - 16 * (u * v) + 16 * (v * v) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have b1 : (2 * u) * (2 * u) = 4 * (u * u) := by
        rw [Int.mul_assoc 2 u (2 * u), Int.mul_comm u (2 * u), Int.mul_assoc 2 u u,
            ← Int.mul_assoc 2 2 (u * u)]; rfl
      have b2 : (2 * u) * (4 * v) = 8 * (u * v) := by
        rw [Int.mul_assoc 2 u (4 * v), Int.mul_comm u (4 * v), Int.mul_assoc 4 v u,
            ← Int.mul_assoc 2 4 (v * u), Int.mul_comm v u]; rfl
      have b3 : (4 * v) * (2 * u) = 8 * (u * v) := by rw [Int.mul_comm, b2]
      have b4 : (4 * v) * (4 * v) = 16 * (v * v) := by
        rw [Int.mul_assoc 4 v (4 * v), Int.mul_comm v (4 * v), Int.mul_assoc 4 v v,
            ← Int.mul_assoc 4 4 (v * v)]; rfl
      rw [b1, b2, b3, b4]; omega
    have hnm : (n - 4) * (v * v) = n * (v * v) - 4 * (v * v) := Int.sub_mul n 4 (v * v)
    rw [hsq, hnm]; omega
  have hsq : 0 ≤ (2 * (n * x) - 4 * (n - 1)) * (2 * (n * x) - 4 * (n - 1)) := int_sq_nonneg _
  have hnm4 : 0 ≤ (n - 4) * ((n - 1) * (n - 1)) :=
    Int.mul_nonneg (by omega) (int_sq_nonneg (n - 1))
  omega
