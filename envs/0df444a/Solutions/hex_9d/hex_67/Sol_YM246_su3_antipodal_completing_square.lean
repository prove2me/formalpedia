-- Prove2me | solution 1 for YM246.su3_antipodal_completing_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:41:26.799557+00:00
-- url     : https://prove2.me/submissions/2f56a710-68d4-4c4d-96c6-dd115a6784a8

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP
import Theorems.hex_ae.hex_8c.Thm_YM246_int_add_sq

open YM246

theorem solution (r x : Int) :
    32 * r * (8 * r * x * x + (1 + 2 * r) * x - 4 * r) =
      (16 * r * x + (1 + 2 * r)) * (16 * r * x + (1 + 2 * r)) -
      (128 * r * r + (1 + 2 * r) * (1 + 2 * r)) := by
  let a := 16 * r * x
  let b := 1 + 2 * r
  have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := int_add_sq a b
  have h2 : a * a = 256 * (r * r * x * x) := by
    change (16 * r * x) * (16 * r * x) = 256 * (r * r * x * x)
    have ht : (16 * r * x) * (16 * r * x) = (16 * 16) * (r * r * x * x) := by
      calc (16 * r * x) * (16 * r * x)
          = 16 * (r * (x * (16 * (r * x)))) := by simp only [Int.mul_assoc]
        _ = 16 * (r * (16 * (x * (r * x)))) := by rw [Int.mul_left_comm x 16 (r * x)]
        _ = 16 * (16 * (r * (x * (r * x)))) := by rw [Int.mul_left_comm r 16 (x * (r * x))]
        _ = 16 * (16 * (r * (r * (x * x)))) := by rw [Int.mul_left_comm x r x]
        _ = (16 * 16) * (r * r * x * x) := by simp only [Int.mul_assoc]
    rw [ht]; rfl
  have h3 : 2 * (a * b) = 32 * r * (b * x) := by
    change 2 * ((16 * r * x) * b) = 32 * r * (b * x)
    have ht : 2 * ((16 * r * x) * b) = (2 * 16) * (r * (b * x)) := by
      calc 2 * ((16 * r * x) * b)
          = (2 * 16) * (r * (x * b)) := by simp only [Int.mul_assoc]
        _ = (2 * 16) * (r * (b * x)) := by rw [Int.mul_comm x b]
    rw [ht]; change 32 * (r * (b * x)) = 32 * r * (b * x)
    exact (Int.mul_assoc 32 r (b * x)).symm
  have h4 : 32 * r * (8 * r * x * x + b * x - 4 * r) =
      256 * (r * r * x * x) + 32 * r * (b * x) - 128 * (r * r) := by
    rw [Int.mul_sub, Int.mul_add]
    have t1 : 32 * r * (8 * r * x * x) = 256 * (r * r * x * x) := by
      have ht : 32 * r * (8 * r * x * x) = (32 * 8) * (r * r * x * x) := by
        calc 32 * r * (8 * r * x * x)
            = 32 * (r * (8 * (r * (x * x)))) := by simp only [Int.mul_assoc]
          _ = 32 * (8 * (r * (r * (x * x)))) := by rw [Int.mul_left_comm r 8 (r * (x * x))]
          _ = (32 * 8) * (r * r * x * x) := by simp only [Int.mul_assoc]
      rw [ht]; rfl
    have t2 : 32 * r * (4 * r) = 128 * (r * r) := by
      have ht : 32 * r * (4 * r) = (32 * 4) * (r * r) := by
        calc 32 * r * (4 * r)
            = 32 * (r * (4 * r)) := Int.mul_assoc 32 r (4 * r)
          _ = 32 * (4 * (r * r)) := by rw [Int.mul_left_comm r 4 r]
          _ = (32 * 4) * (r * r) := by rw [Int.mul_assoc]
      rw [ht]; rfl
    rw [t1, t2]
  have hc : 128 * r * r = 128 * (r * r) := Int.mul_assoc 128 r r
  change 32 * r * (8 * r * x * x + b * x - 4 * r) = (a + b) * (a + b) - (128 * r * r + b * b)
  omega
