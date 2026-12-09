-- Prove2me | solution 2 for NDLEnergy.kantorovich_four_term_master_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:03:33.123015+00:00
-- url     : https://prove2.me/submissions/cc7cbca3-c5c0-4cc5-a1f8-bae33fd4f71f

import Definitions.hex_b3.hex_57.Def_NormalizedDistanceLaplacianEnergyCore_9N4TBM

open NDLEnergy

theorem solution (D M S R P Gap Dir E2 : Int)
    (hE2 : E2 = (D + 1) * P - D * (S * S - R) - Gap)
    (hDir : Dir = 2 * (M * S - P)) :
    4 * D * E2 =
      (D + 1) * (D + 1) * (M * M) + 4 * (D * D) * R
      - (2 * D * S - (D + 1) * M) * (2 * D * S - (D + 1) * M)
      - 4 * D * Gap - 2 * D * (D + 1) * Dir := by
  rw [hE2, hDir]
  have hsq :
      (2 * D * S - (D + 1) * M) * (2 * D * S - (D + 1) * M)
      = 4 * (D * D) * (S * S) - 4 * D * (D + 1) * (M * S) + (D + 1) * (D + 1) * (M * M) := by
    have a1 : (2 * D * S - (D + 1) * M) * (2 * D * S - (D + 1) * M) =
        (2 * D * S) * (2 * D * S) - (2 * D * S) * ((D + 1) * M)
        - ((D + 1) * M) * (2 * D * S) + ((D + 1) * M) * ((D + 1) * M) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      omega
    have a2 : (2 * D * S) * (2 * D * S) = 4 * (D * D) * (S * S) := by
      have c0 : (2 * D * S) * (2 * D * S) = 2 * (D * (S * (2 * (D * S)))) := by
        rw [Int.mul_assoc 2 D S, Int.mul_assoc 2 (D * S) (2 * (D * S)), Int.mul_assoc D S (2 * (D * S))]
      have c1 : D * (S * (2 * (D * S))) = 2 * (D * (D * (S * S))) := by
        rw [Int.mul_left_comm S 2 (D * S), Int.mul_left_comm D 2 (S * (D * S))]
        rw [Int.mul_left_comm S D S]
      have c2 : 2 * (2 * (D * (D * (S * S)))) = 4 * (D * D) * (S * S) := by
        rw [← Int.mul_assoc 2 2 _, ← Int.mul_assoc D D (S * S), ← Int.mul_assoc (2 * 2) (D * D) (S * S)]
        rfl
      rw [c0, c1, c2]
    have a3 : (2 * D * S) * ((D + 1) * M) = 2 * D * (D + 1) * (M * S) := by
      rw [Int.mul_assoc, Int.mul_left_comm S (D + 1), Int.mul_comm S M, ← Int.mul_assoc]
    have a4 : ((D + 1) * M) * (2 * D * S) = 2 * D * (D + 1) * (M * S) := by
      rw [Int.mul_comm ((D + 1) * M) (2 * D * S), a3]
    have a5 : ((D + 1) * M) * ((D + 1) * M) = (D + 1) * (D + 1) * (M * M) := by
      rw [Int.mul_assoc, Int.mul_left_comm M (D + 1), ← Int.mul_assoc]
    have a6 : 4 * D * (D + 1) * (M * S) = 2 * D * (D + 1) * (M * S) + 2 * D * (D + 1) * (M * S) := by
      have h4 : (4 : Int) = 2 + 2 := rfl
      rw [h4, Int.add_mul, Int.add_mul, Int.add_mul]
    rw [a1, a2, a3, a4, a5, a6]
    omega
  have hl : 4 * D * ((D + 1) * P - D * (S * S - R) - Gap) =
      4 * D * (D + 1) * P - 4 * (D * D) * (S * S) + 4 * (D * D) * R - 4 * D * Gap := by
    rw [Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have b1 : 4 * D * ((D + 1) * P) = 4 * D * (D + 1) * P := (Int.mul_assoc _ _ _).symm
    have b2 : 4 * D * (D * (S * S)) = 4 * (D * D) * (S * S) := by
      rw [Int.mul_assoc 4 D (D * (S * S)), ← Int.mul_assoc D D (S * S), ← Int.mul_assoc 4 (D * D) (S * S)]
    have b3 : 4 * D * (D * R) = 4 * (D * D) * R := by
      rw [Int.mul_assoc 4 D (D * R), ← Int.mul_assoc D D R, ← Int.mul_assoc 4 (D * D) R]
    rw [b1, b2, b3]
    omega
  have hr2 : 2 * D * (D + 1) * (2 * (M * S - P)) =
      4 * D * (D + 1) * (M * S) - 4 * D * (D + 1) * P := by
    have c1 : 2 * D * (D + 1) * (2 * (M * S - P)) = 4 * D * (D + 1) * (M * S - P) := by
      rw [Int.mul_left_comm (2 * D * (D + 1)) 2 (M * S - P)]
      rw [← Int.mul_assoc 2 (2 * D * (D + 1)) (M * S - P)]
      have c2 : 2 * (2 * D * (D + 1)) = 4 * D * (D + 1) := by
        rw [← Int.mul_assoc 2 (2 * D) (D + 1), ← Int.mul_assoc 2 2 D]
        rfl
      rw [c2]
    rw [c1, Int.mul_sub]
  rw [hsq, hl, hr2]
  omega
