-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm66_chain_termination_exact_third
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:25:40.253843+00:00
-- url     : https://prove2.me/submissions/97f64509-144c-4b26-8f4c-1ac386e1e3f1

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution :
    (∀ r S D d : Int, 2 ≤ r → 0 < D → 3 * d ≤ D → r * D < (r + 1) * S → 2 * d < S) ∧
    (∀ D yn : Int, D ≤ 6 * yn → 3 * yn ≤ D → D * D ≤ 9 * yn * (D - 2 * yn)) := by
  constructor
  · intro r S D d hr hD hd hlt
    have h1 : 2 * (r + 1) ≤ 3 * r := by omega
    have h2 : 3 * ((r + 1) * (2 * d)) ≤ 3 * (r * D) := by
      have hA : (r + 1) * (3 * (2 * d)) ≤ (r + 1) * (2 * D) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have hB : 2 * (r + 1) * D ≤ 3 * r * D :=
        Int.mul_le_mul_of_nonneg_right h1 (by omega)
      have hA' : 3 * ((r + 1) * (2 * d)) = (r + 1) * (3 * (2 * d)) := by
        rw [Int.mul_left_comm]
      have hC : (r + 1) * (2 * D) = 2 * (r + 1) * D := by
        rw [Int.mul_comm (r + 1) (2 * D), Int.mul_assoc 2 D (r + 1), Int.mul_comm D (r + 1), ← Int.mul_assoc]
      have hD' : 3 * (r * D) = 3 * r * D := (Int.mul_assoc 3 r D).symm
      omega
    have h3 : (r + 1) * (2 * d) ≤ r * D := by omega
    have h4 : (r + 1) * (2 * d) < (r + 1) * S := by omega
    by_cases hle : S ≤ 2 * d
    · have : (r + 1) * S ≤ (r + 1) * (2 * d) := Int.mul_le_mul_of_nonneg_left hle (by omega)
      omega
    · omega
  · intro D yn hlo hhi
    have hident : 9 * yn * (D - 2 * yn) - D * D = (D - 3 * yn) * (6 * yn - D) := by
      rw [Int.mul_sub, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have h1 : D * (6 * yn) = 6 * (D * yn) := by rw [Int.mul_left_comm]
      have h2 : 3 * yn * (6 * yn) = 18 * (yn * yn) := by
        rw [Int.mul_assoc, Int.mul_left_comm yn 6 yn, ← Int.mul_assoc 3 6]
        rfl
      have h3 : 3 * yn * D = 3 * (D * yn) := by rw [Int.mul_assoc, Int.mul_comm yn D]
      have h4 : 9 * yn * D = 9 * (D * yn) := by rw [Int.mul_assoc, Int.mul_comm yn D]
      have h5 : 9 * yn * (2 * yn) = 18 * (yn * yn) := by
        rw [Int.mul_assoc, Int.mul_left_comm yn 2 yn, ← Int.mul_assoc 9 2]
        rfl
      rw [h1, h2, h3, h4, h5]
      omega
    have hnn : 0 ≤ (D - 3 * yn) * (6 * yn - D) := Int.mul_nonneg (by omega) (by omega)
    omega
