-- Prove2me | solution 1 for YM246.su2_cartan_completing_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:41:04.243043+00:00
-- url     : https://prove2.me/submissions/905e478d-5b07-40f8-b8b1-8570d09e2c98

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem solution (r x : Int) :
    32 * r * (8 * r * x * x + x - 4 * r) =
      (16 * r * x + 1) * (16 * r * x + 1) - (128 * r * r + 1) := by
  have hl : 32 * r * (8 * r * x * x + x - 4 * r) =
      256 * (r * r * x * x) + 32 * (r * x) - 128 * (r * r) := by
    rw [Int.mul_sub, Int.mul_add]
    have t1 : 32 * r * (8 * r * x * x) = 256 * (r * r * x * x) := by
      have h1 : 32 * r * (8 * r * x * x) = (32 * 8) * (r * r * x * x) := by
        calc 32 * r * (8 * r * x * x)
            = 32 * (r * (8 * (r * (x * x)))) := by simp only [Int.mul_assoc]
          _ = 32 * (8 * (r * (r * (x * x)))) := by rw [Int.mul_left_comm r 8 (r * (x * x))]
          _ = (32 * 8) * (r * r * x * x) := by simp only [Int.mul_assoc]
      rw [h1]; rfl
    have t2 : 32 * r * x = 32 * (r * x) := Int.mul_assoc 32 r x
    have t3 : 32 * r * (4 * r) = 128 * (r * r) := by
      have h3 : 32 * r * (4 * r) = (32 * 4) * (r * r) := by
        calc 32 * r * (4 * r)
            = 32 * (r * (4 * r)) := Int.mul_assoc 32 r (4 * r)
          _ = 32 * (4 * (r * r)) := by rw [Int.mul_left_comm r 4 r]
          _ = (32 * 4) * (r * r) := by rw [Int.mul_assoc]
      rw [h3]; rfl
    rw [t1, t2, t3]
  have hr : (16 * r * x + 1) * (16 * r * x + 1) =
      256 * (r * r * x * x) + 32 * (r * x) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    have t1 : (16 * r * x) * (16 * r * x) = 256 * (r * r * x * x) := by
      have h1 : (16 * r * x) * (16 * r * x) = (16 * 16) * (r * r * x * x) := by
        calc (16 * r * x) * (16 * r * x)
            = 16 * (r * (x * (16 * (r * x)))) := by simp only [Int.mul_assoc]
          _ = 16 * (r * (16 * (x * (r * x)))) := by rw [Int.mul_left_comm x 16 (r * x)]
          _ = 16 * (16 * (r * (x * (r * x)))) := by rw [Int.mul_left_comm r 16 (x * (r * x))]
          _ = 16 * (16 * (r * (r * (x * x)))) := by rw [Int.mul_left_comm x r x]
          _ = (16 * 16) * (r * r * x * x) := by simp only [Int.mul_assoc]
      rw [h1]; rfl
    have t2 : 16 * r * x = 16 * (r * x) := Int.mul_assoc 16 r x
    rw [t1, t2]
    omega
  rw [hl, hr]
  have hc : 128 * r * r = 128 * (r * r) := Int.mul_assoc 128 r r
  rw [hc]
  omega
