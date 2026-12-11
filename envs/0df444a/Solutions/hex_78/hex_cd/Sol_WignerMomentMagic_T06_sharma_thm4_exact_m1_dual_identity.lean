-- Prove2me | solution 1 for WignerMomentMagic.T06_sharma_thm4_exact_m1_dual_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:51:43.300417+00:00
-- url     : https://prove2.me/submissions/95670580-41f6-490f-a4f7-0b7356e0373c

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic

theorem solution (D P b N : Int)
    (hOpt : (D + P) * (D + P) * b - 2 * (P + b) * (D + P) * P + (P + b) * (P + b) * D
            + (D + 2 * P + b) * (D + 2 * P + b) * N ≥ 0)
    (hDenPos : 0 < D + 2 * P + b) :
    P * P - D * b ≤ (D + 2 * P + b) * N := by
  have hL1 : (D + P) * (D + P) * b = D * (D * b) + 2 * (D * b * P) + b * (P * P) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : D * D * b = D * (D * b) := Int.mul_assoc _ _ _
    have e2 : D * P * b = D * b * P := by rw [Int.mul_assoc, Int.mul_comm P b, ← Int.mul_assoc]
    have e3 : P * D * b = D * b * P := by rw [Int.mul_comm P D, Int.mul_assoc, Int.mul_comm P b, ← Int.mul_assoc]
    have e4 : P * P * b = b * (P * P) := Int.mul_comm _ _
    rw [e1, e2, e3, e4]; omega
  have hL2 : 2 * (P + b) * (D + P) * P = 2 * (D * (P * P)) + 2 * (D * b * P) + 2 * (P * (P * P)) + 2 * (b * (P * P)) := by
    have s1 : 2 * (P + b) = 2 * P + 2 * b := Int.mul_add 2 P b
    rw [s1, Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : 2 * P * D * P = 2 * (D * (P * P)) := by
      rw [Int.mul_assoc 2 P D, Int.mul_comm P D, Int.mul_assoc 2 (D * P) P, Int.mul_assoc D P P]
    have e2 : 2 * P * P * P = 2 * (P * (P * P)) := by
      rw [Int.mul_assoc 2 P P, Int.mul_assoc 2 (P * P) P, Int.mul_assoc P P P]
    have e3 : 2 * b * D * P = 2 * (D * b * P) := by
      rw [Int.mul_assoc 2 b D, Int.mul_comm b D, Int.mul_assoc 2 (D * b) P]
    have e4 : 2 * b * P * P = 2 * (b * (P * P)) := by
      rw [Int.mul_assoc 2 b P, Int.mul_assoc 2 (b * P) P, Int.mul_assoc b P P]
    rw [e1, e2, e3, e4]; omega
  have hL3 : (P + b) * (P + b) * D = D * (P * P) + 2 * (D * b * P) + b * (D * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.add_mul, Int.add_mul, Int.add_mul]
    have e1 : P * P * D = D * (P * P) := Int.mul_comm _ _
    have e2 : P * b * D = D * b * P := by
      rw [Int.mul_comm (P * b) D, Int.mul_comm P b, ← Int.mul_assoc D b P]
    have e3 : b * P * D = D * b * P := by
      rw [Int.mul_comm (b * P) D, ← Int.mul_assoc D b P]
    have e4 : b * b * D = b * (D * b) := by
      rw [Int.mul_assoc b b D, Int.mul_comm b D]
    rw [e1, e2, e3, e4]; omega
  have hR : (D + 2 * P + b) * (D * b - P * P)
      = D * (D * b) - D * (P * P) + 2 * (D * b * P) - 2 * (P * (P * P)) + b * (D * b) - b * (P * P) := by
    rw [Int.add_mul, Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub]
    have e1 : 2 * P * (D * b) = 2 * (D * b * P) := by rw [Int.mul_assoc 2 P (D * b), Int.mul_comm P (D * b)]
    have e2 : 2 * P * (P * P) = 2 * (P * (P * P)) := Int.mul_assoc _ _ _
    rw [e1, e2]; omega
  have hid : (D + P) * (D + P) * b - 2 * (P + b) * (D + P) * P + (P + b) * (P + b) * D
      = (D + 2 * P + b) * (D * b - P * P) := by
    rw [hL1, hL2, hL3, hR]; omega
  rw [hid] at hOpt
  have hfac : (D + 2 * P + b) * (D * b - P * P) + (D + 2 * P + b) * (D + 2 * P + b) * N
      = (D + 2 * P + b) * (D * b - P * P + (D + 2 * P + b) * N) := by
    rw [Int.mul_assoc (D + 2 * P + b) (D + 2 * P + b) N, ← Int.mul_add]
  rw [hfac] at hOpt
  cases Int.decLt (D * b - P * P + (D + 2 * P + b) * N) 0 with
  | isTrue hneg =>
    have hpos2 : 0 < -(D * b - P * P + (D + 2 * P + b) * N) := by omega
    have hm := Int.mul_pos hDenPos hpos2
    rw [Int.mul_neg] at hm
    omega
  | isFalse hge => omega
