-- Prove2me | solution 2 for QuantumBiologicalClocks.T36_overdamped_tur_nogo_sum_of_squares
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:20:59.820944+00:00
-- url     : https://prove2.me/submissions/4c14a76e-8695-4f75-8b2f-46dd0f06ac5a

import Theorems.hex_d1.hex_e1.Thm_QuantumBiologicalClocks_mul_add_sq
import Theorems.hex_6c.hex_31.Thm_QuantumBiologicalClocks_mul_sub_sq
import Theorems.hex_15.hex_5a.Thm_QuantumBiologicalClocks_sq_nonneg

open QuantumBiologicalClocks

theorem solution (a : Int) (ha : 0 ≤ a) :
    let a2 := a * a
    let lhs := 64 * ((1 + a) * (1 + a)) - 8 * (7 + a) * ((1 - a) * (1 - a))
               + ((1 - a) * (1 - a)) * ((1 - a) * (1 - a))
    let rhs := (a2 - 6 * a - 3) * (a2 - 6 * a - 3) + 192 * a
    lhs = rhs ∧ 0 < rhs := by
  dsimp only
  have h_1pa : (1 + a) * (1 + a) = 1 + 2 * a + a * a := by
    rw [mul_add_sq 1 a]; omega
  have h_1ma : (1 - a) * (1 - a) = 1 - 2 * a + a * a := by
    rw [mul_sub_sq 1 a]; omega
  have h_1ma4 : (1 - 2 * a + a * a) * (1 - 2 * a + a * a)
      = 1 - 4 * a + 6 * (a * a) - 4 * (a * a * a) + (a * a) * (a * a) := by
    rw [mul_add_sq (1 - 2 * a) (a * a), mul_sub_sq 1 (2 * a)]
    have e1 : (2 * a) * (2 * a) = 4 * (a * a) := by
      rw [Int.mul_assoc, Int.mul_left_comm a 2 a, ← Int.mul_assoc]; rfl
    have e2 : 2 * (1 - 2 * a) * (a * a) = 2 * (a * a) - 4 * (a * a * a) := by
      have : 2 * (1 - 2 * a) = 2 - 4 * a := by omega
      rw [this, Int.sub_mul]
      have : 4 * a * (a * a) = 4 * (a * a * a) := by
        rw [Int.mul_assoc 4 a (a * a), ← Int.mul_assoc a a a]
      omega
    omega
  have h_mid : 8 * (7 + a) * (1 - 2 * a + a * a)
      = 56 - 104 * a + 40 * (a * a) + 8 * (a * a * a) := by
    have : 8 * (7 + a) = 56 + 8 * a := by omega
    rw [this, Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub]
    have c1 : 8 * a * (2 * a) = 16 * (a * a) := by
      rw [Int.mul_assoc, Int.mul_left_comm a 2 a, ← Int.mul_assoc]; rfl
    have c2 : 8 * a * (a * a) = 8 * (a * a * a) := by
      rw [Int.mul_assoc 8 a (a * a), ← Int.mul_assoc a a a]
    omega
  have h_rhs : (a * a - 6 * a - 3) * (a * a - 6 * a - 3)
      = (a * a) * (a * a) - 12 * (a * a * a) + 30 * (a * a) + 36 * a + 9 := by
    rw [mul_sub_sq (a * a - 6 * a) 3, mul_sub_sq (a * a) (6 * a)]
    have d1 : (6 * a) * (6 * a) = 36 * (a * a) := by
      rw [Int.mul_assoc, Int.mul_left_comm a 6 a, ← Int.mul_assoc]; rfl
    have d2 : 2 * (a * a) * (6 * a) = 12 * (a * a * a) := by
      have p1 : 2 * (a * a) * (6 * a) = (2 * 6) * ((a * a) * a) := by
        rw [Int.mul_assoc 2 (a * a) (6 * a), Int.mul_left_comm (a * a) 6 a, ← Int.mul_assoc 2 6 ((a * a) * a)]
      exact p1
    have d3 : 2 * (a * a - 6 * a) * 3 = 6 * (a * a) - 36 * a := by
      rw [Int.mul_sub, Int.sub_mul]; omega
    omega
  have h_64 : 64 * (1 + 2 * a + a * a) = 64 + 128 * a + 64 * (a * a) := by
    rw [Int.mul_add, Int.mul_add]; omega
  rw [h_1pa, h_1ma, h_1ma4, h_mid, h_64]
  constructor
  · omega
  · have hsq : 0 ≤ (a * a - 6 * a - 3) * (a * a - 6 * a - 3) := sq_nonneg _
    if h0 : a = 0 then
      subst h0; decide
    else
      omega
