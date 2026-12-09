-- Prove2me | solution 1 for ParityPackingRigidityCore.thm_amgm_cube
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T21:30:43.089767+00:00
-- url     : https://prove2.me/submissions/ba15cccf-77e4-403f-a3ef-1d99e9f84252

import Definitions.hex_e7.hex_b3.Def_ParityPackingRigidityCore_9F19NQ
import Theorems.hex_76.hex_d6.Thm_ParityPackingRigidityCore_thm_amgm_cube_raw

open ParityPackingRigidityCore

theorem solution (X A B : Nat)
    (h : X * X * X ≤ A * (B * B)) :
    3 * X ≤ A + 2 * B := by
  have h27 : (3 * X) * (3 * X) * (3 * X) ≤ (A + 2 * B) * (A + 2 * B) * (A + 2 * B) := by
    have hmul : 27 * (X * X * X) ≤ 27 * (A * (B * B)) := Nat.mul_le_mul_left 27 h
    have hraw := thm_amgm_cube_raw A B
    have h27X : (3 * X) * (3 * X) * (3 * X) = 27 * (X * X * X) := by
      have ha : (3 * X) * (3 * X) = 9 * (X * X) := by
        calc (3 * X) * (3 * X) = 3 * (X * (3 * X)) := Nat.mul_assoc 3 X (3 * X)
          _ = 3 * (3 * (X * X)) := by rw [Nat.mul_left_comm X 3 X]
          _ = 9 * (X * X) := by rw [← Nat.mul_assoc]
      rw [ha]
      calc 9 * (X * X) * (3 * X) = 9 * ((X * X) * (3 * X)) := Nat.mul_assoc _ _ _
        _ = 9 * (3 * (X * X * X)) := by rw [Nat.mul_left_comm (X * X) 3 X]
        _ = 27 * (X * X * X) := by rw [← Nat.mul_assoc]
    rw [h27X]
    exact Nat.le_trans hmul hraw
  by_cases hle : 3 * X ≤ A + 2 * B
  · exact hle
  · exfalso
    have hgt : A + 2 * B + 1 ≤ 3 * X := by omega
    have hcube : (A + 2 * B + 1) * (A + 2 * B + 1) * (A + 2 * B + 1) ≤ (3 * X) * (3 * X) * (3 * X) :=
      Nat.mul_le_mul (Nat.mul_le_mul hgt hgt) hgt
    have hstrict : (A + 2 * B) * (A + 2 * B) * (A + 2 * B) <
        (A + 2 * B + 1) * (A + 2 * B + 1) * (A + 2 * B + 1) := by
      let S := A + 2 * B
      have h1 : S * S < (S + 1) * (S + 1) := by
        rw [Nat.add_mul S 1 (S + 1), Nat.mul_add S S 1, Nat.one_mul, Nat.mul_one]
        omega
      have h2 : S * S * S < (S + 1) * (S + 1) * (S + 1) := by
        rw [Nat.mul_add ((S + 1) * (S + 1)) S 1, Nat.mul_one]
        have h3 : S * S * S ≤ (S + 1) * (S + 1) * S := Nat.mul_le_mul_right S (Nat.le_of_lt h1)
        have hpos : 0 < (S + 1) * (S + 1) := Nat.mul_pos (Nat.succ_pos S) (Nat.succ_pos S)
        omega
      exact h2
    omega
