-- Prove2me | solution 1 for SignedHermitianBN.quintic_derivative_factorizations
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:35:01.410545+00:00
-- url     : https://prove2.me/submissions/93634587-a3c5-4f5b-85ce-d9d26a719e5e

import Definitions.hex_f0.hex_85.Def_SignedHermitianBollobasNikiforovCore_81JB98

open SignedHermitianBN SignedHermitianBN.Z5

theorem solution (T p : Int) :
    (4 * p * (T - p) - 10 * p - T * (T - 5) = (T - 2 * p) * (5 - (T - 2 * p))) ∧
    (4 * (p * p) - (T + 2 * p) * (T - p) = (2 * p - T) * (3 * p + T)) := by
  constructor
  · have h1 : 4 * p * (T - p) = 4 * (p * T) - 4 * (p * p) := by
      rw [Int.mul_sub, Int.mul_assoc 4 p T, Int.mul_assoc 4 p p]
    have h2 : T * (T - 5) = T * T - 5 * T := by rw [Int.mul_sub, Int.mul_comm T 5]
    have h3 : (T - 2 * p) * (5 - (T - 2 * p)) = 5 * T - 10 * p - T * T + 4 * (p * T) - 4 * (p * p) := by
      rw [Int.mul_sub, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub,
          Int.mul_comm T 5, Int.mul_comm (2 * p) 5, Int.mul_comm T (2 * p)]
      have a1 : 2 * p * (2 * p) = 4 * (p * p) := by
        rw [Int.mul_assoc 2 p (2 * p), Int.mul_left_comm p 2 p, ← Int.mul_assoc 2 2 (p * p)]; rfl
      have a2 : 2 * p * T = 2 * (p * T) := Int.mul_assoc 2 p T
      have a3 : 5 * (2 * p) = 10 * p := by rw [← Int.mul_assoc 5 2 p]; rfl
      rw [a1, a2, a3]
      omega
    rw [h1, h2, h3]; omega
  · have h1 : (T + 2 * p) * (T - p) = T * T + p * T - 2 * (p * p) := by
      rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm T p, Int.mul_assoc 2 p T, Int.mul_assoc 2 p p]
      omega
    have h2 : (2 * p - T) * (3 * p + T) = 6 * (p * p) - p * T - T * T := by
      rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm T (3 * p), Int.mul_assoc 2 p T]
      have a1 : 2 * p * (3 * p) = 6 * (p * p) := by
        rw [Int.mul_assoc 2 p (3 * p), Int.mul_left_comm p 3 p, ← Int.mul_assoc 2 3 (p * p)]; rfl
      have a2 : 3 * p * T = 3 * (p * T) := Int.mul_assoc 3 p T
      rw [a1, a2]; omega
    rw [h1, h2]; omega
