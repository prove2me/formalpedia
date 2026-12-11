-- Prove2me | solution 1 for BornRigidity.contiguous_numerator_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:33:02.277654+00:00
-- url     : https://prove2.me/submissions/a614e3d1-3a0b-483f-aa3a-6103e8b166b9

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem solution (k d r : Int) :
    (k - r + 1) * (k + d - 2) - (k + 1) * (k + d + r - 2) = -(r * (2 * k + d - 1)) := by
  have h1 : (k - r + 1) * (k + d - 2) =
      k * k + k * d - 2 * k - r * k - r * d + 2 * r + k + d - 2 := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.neg_mul, Int.mul_neg, Int.one_mul]
    omega
  have h2 : (k + 1) * (k + d + r - 2) =
      k * k + k * d + k * r - 2 * k + k + d + r - 2 := by
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_neg, Int.one_mul]
    omega
  have h3 : r * k = k * r := Int.mul_comm r k
  have h4 : r * (2 * k) = 2 * (r * k) := by
    rw [← Int.mul_assoc, Int.mul_comm r 2, Int.mul_assoc]
  have h5 : -(r * (2 * k + d - 1)) = -(2 * (r * k)) - r * d + r := by
    simp only [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_one]
    rw [h4]
    omega
  rw [h1, h2, h5, ← h3]
  omega
