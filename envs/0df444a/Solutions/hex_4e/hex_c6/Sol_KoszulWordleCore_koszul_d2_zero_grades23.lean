-- Prove2me | solution 1 for KoszulWordleCore.koszul_d2_zero_grades23
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T08:09:07.866396+00:00
-- url     : https://prove2.me/submissions/5a60ca46-0fad-4590-a1af-afbe28290fb0

import Definitions.hex_b6.hex_d0.Def_KoszulWordleCore_9T0879

open KoszulWordleCore

theorem solution (a b c x y z w : Int) :
    (a * (-b * w) + b * (a * w) = 0) ∧
    (a * (-b * x - c * y) + b * (a * x - c * z) + c * (a * y + b * z) = 0) ∧
    (-b * (c * w) - c * (-b * w) = 0 ∧
      a * (c * w) - c * (a * w) = 0 ∧
      a * (-b * w) + b * (a * w) = 0) := by
  have hab : ∀ p q r : Int, p * (q * r) = q * (p * r) := by
    intro p q r
    calc p * (q * r) = (p * q) * r := (Int.mul_assoc _ _ _).symm
      _ = (q * p) * r := by rw [Int.mul_comm p q]
      _ = q * (p * r) := Int.mul_assoc _ _ _
  have h1 : a * (-b * w) + b * (a * w) = 0 := by
    rw [Int.neg_mul, Int.mul_neg, hab a b w]; omega
  refine ⟨h1, ?_, ?_, ?_, h1⟩
  · rw [Int.mul_sub, Int.mul_sub, Int.mul_add, Int.neg_mul, Int.mul_neg]
    rw [hab a b x, hab a c y, hab b c z]
    omega
  · rw [Int.neg_mul, Int.neg_mul, Int.mul_neg, hab c b w]; omega
  · rw [hab a c w]; omega
