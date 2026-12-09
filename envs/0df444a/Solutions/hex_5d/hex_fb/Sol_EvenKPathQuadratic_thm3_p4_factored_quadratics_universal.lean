-- Prove2me | solution 1 for EvenKPathQuadratic.thm3_p4_factored_quadratics_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:25:19.168556+00:00
-- url     : https://prove2.me/submissions/cf121bbc-62bc-4f24-8569-d9d8c5042917

import Definitions.hex_bf.hex_db.Def_EvenKPathQuadraticCore_8G3A3S

open EvenKPathQuadratic

theorem solution (s : Int) :
    (-3 - 6 * s - 3 * s * s = -3 * (s + 1) * (s + 1)) ∧
    (8 + 14 * s + 6 * s * s = 2 * (s + 1) * (3 * s + 4)) ∧
    (-16 - 24 * s - 9 * s * s = -(3 * s + 4) * (3 * s + 4)) ∧
    (24 + 34 * s + 12 * s * s = 2 * (3 * s + 4) * (2 * s + 3)) ∧
    (-27 - 36 * s - 12 * s * s = -3 * (2 * s + 3) * (2 * s + 3)) ∧
    (30 + 38 * s + 12 * s * s = 2 * (3 * s + 5) * (2 * s + 3)) ∧
    (-25 - 30 * s - 9 * s * s = -(3 * s + 5) * (3 * s + 5)) ∧
    (20 + 22 * s + 6 * s * s = 2 * (3 * s + 5) * (s + 2)) := by
  have expand2 : ∀ (a b c d : Int), (a * s + b) * (c * s + d) = a * c * (s * s) + (a * d + b * c) * s + b * d := by
    intro a b c d
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have h1 : a * s * (c * s) = a * c * (s * s) := by
      calc a * s * (c * s) = a * (s * (c * s)) := Int.mul_assoc a s (c * s)
        _ = a * (c * (s * s)) := by rw [Int.mul_left_comm s c s]
        _ = a * c * (s * s) := (Int.mul_assoc a c (s * s)).symm
    have h2 : a * s * d = a * d * s := by
      calc a * s * d = a * (s * d) := Int.mul_assoc a s d
        _ = a * (d * s) := by rw [Int.mul_comm s d]
        _ = a * d * s := (Int.mul_assoc a d s).symm
    have h3 : b * (c * s) = b * c * s := (Int.mul_assoc b c s).symm
    rw [h1, h2, h3, Int.add_mul]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := expand2 1 1 1 1; simp only [Int.one_mul, Int.mul_one] at h
    rw [Int.mul_assoc (-3) (s + 1) (s + 1), h, Int.mul_add, Int.mul_add, Int.mul_assoc 3 s s]; omega
  · have h := expand2 1 1 3 4; simp only [Int.one_mul] at h
    rw [Int.mul_assoc 2 (s + 1) (3 * s + 4), h, Int.mul_add, Int.mul_add, Int.mul_assoc 6 s s]; omega
  · have h := expand2 3 4 3 4
    rw [Int.neg_mul, h, Int.mul_assoc 9 s s]; omega
  · have h := expand2 3 4 2 3
    rw [Int.mul_assoc 2 (3 * s + 4) (2 * s + 3), h, Int.mul_add, Int.mul_add, Int.mul_assoc 12 s s]; omega
  · have h := expand2 2 3 2 3
    rw [Int.mul_assoc (-3) (2 * s + 3) (2 * s + 3), h, Int.mul_add, Int.mul_add, Int.mul_assoc 12 s s]; omega
  · have h := expand2 3 5 2 3
    rw [Int.mul_assoc 2 (3 * s + 5) (2 * s + 3), h, Int.mul_add, Int.mul_add, Int.mul_assoc 12 s s]; omega
  · have h := expand2 3 5 3 5
    rw [Int.neg_mul, h, Int.mul_assoc 9 s s]; omega
  · have h := expand2 3 5 1 2; simp only [Int.one_mul, Int.mul_one] at h
    rw [Int.mul_assoc 2 (3 * s + 5) (s + 2), h, Int.mul_add, Int.mul_add, Int.mul_assoc 6 s s]; omega
