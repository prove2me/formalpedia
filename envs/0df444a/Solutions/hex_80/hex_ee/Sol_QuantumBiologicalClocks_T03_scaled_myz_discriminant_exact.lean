-- Prove2me | solution 1 for QuantumBiologicalClocks.T03_scaled_myz_discriminant_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:12:52.625897+00:00
-- url     : https://prove2.me/submissions/289f2fc7-3e98-4b16-828e-0a690b419e94

import Theorems.hex_d1.hex_e1.Thm_QuantumBiologicalClocks_mul_add_sq
import Theorems.hex_6c.hex_31.Thm_QuantumBiologicalClocks_mul_sub_sq

open QuantumBiologicalClocks

theorem solution (Om S two_gp : Int) :
    4 * (2 * S * (S + two_gp) + 16 * Om * Om) - (3 * S + two_gp) * (3 * S + two_gp)
      = 64 * Om * Om - (S - two_gp) * (S - two_gp) := by
  rw [mul_add_sq (3 * S) two_gp, mul_sub_sq S two_gp]
  have h1 : 4 * (2 * S * (S + two_gp) + 16 * Om * Om)
      = 8 * (S * S) + 8 * (S * two_gp) + 64 * (Om * Om) := by
    rw [Int.mul_add, Int.mul_add (2 * S) S two_gp, Int.mul_add 4]
    have a1 : 4 * (2 * S * S) = 8 * (S * S) := by
      rw [Int.mul_assoc 2 S S, ← Int.mul_assoc 4 2 (S * S)]; rfl
    have a2 : 4 * (2 * S * two_gp) = 8 * (S * two_gp) := by
      rw [Int.mul_assoc 2 S two_gp, ← Int.mul_assoc 4 2 (S * two_gp)]; rfl
    have a3 : 4 * (16 * Om * Om) = 64 * (Om * Om) := by
      rw [Int.mul_assoc 16 Om Om, ← Int.mul_assoc 4 16 (Om * Om)]; rfl
    omega
  have h2 : (3 * S) * (3 * S) = 9 * (S * S) := by
    rw [Int.mul_assoc, Int.mul_left_comm S 3 S, ← Int.mul_assoc]; rfl
  have h3 : 2 * (3 * S) * two_gp = 6 * (S * two_gp) := by
    rw [← Int.mul_assoc 2 3 S, Int.mul_assoc]; rfl
  have h4 : 2 * S * two_gp = 2 * (S * two_gp) := Int.mul_assoc 2 S two_gp
  have h5 : 64 * Om * Om = 64 * (Om * Om) := Int.mul_assoc 64 Om Om
  omega
