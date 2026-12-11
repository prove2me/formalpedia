-- Prove2me | solution 2 for DualChowExtensions.quad_expand_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:16:30.469955+00:00
-- url     : https://prove2.me/submissions/c68698f1-f5ac-4ae7-96ec-4e6bd38c1db1

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (a0 a1 a2 a3 s1 s2 s3 t0 t1 t2 t3 x0 x1 x2 x3 : Int) :
    (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3) * (a0 * x0 + a1 * x1 + a2 * x2 + a3 * x3)
      - (s1 * x1 + s2 * x2 + s3 * x3) * (t0 * x0 + t1 * x1 + t2 * x2 + t3 * x3)
    = (a0 * a0) * (x0 * x0)
      + (2 * a0 * a1 - s1 * t0) * (x0 * x1)
      + (2 * a0 * a2 - s2 * t0) * (x0 * x2)
      + (2 * a0 * a3 - s3 * t0) * (x0 * x3)
      + (a1 * a1 - s1 * t1) * (x1 * x1)
      + (2 * a1 * a2 - s1 * t2 - s2 * t1) * (x1 * x2)
      + (2 * a1 * a3 - s1 * t3 - s3 * t1) * (x1 * x3)
      + (a2 * a2 - s2 * t2) * (x2 * x2)
      + (2 * a2 * a3 - s2 * t3 - s3 * t2) * (x2 * x3)
      + (a3 * a3 - s3 * t3) * (x3 * x3) := by
  have swap4 : ∀ p q r w : Int, (p * q) * (r * w) = (p * r) * (q * w) := by
    intro p q r w
    rw [Int.mul_assoc, Int.mul_left_comm q r w, ← Int.mul_assoc]
  have swap4c : ∀ p q r w : Int, (p * q) * (r * w) = (p * r) * (w * q) := by
    intro p q r w
    rw [swap4, Int.mul_comm q w]
  have mul2 : ∀ p q : Int, (2 * p) * q = p * q + p * q := by
    intro p q; rw [Int.mul_assoc]; omega
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul]
  -- Normalize every product of the form (c1 * xi) * (c2 * xj) with i ≤ j
  have h00 : (a0 * x0) * (a0 * x0) = (a0 * a0) * (x0 * x0) := swap4 _ _ _ _
  have h01 : (a0 * x0) * (a1 * x1) = (a0 * a1) * (x0 * x1) := swap4 _ _ _ _
  have h10 : (a1 * x1) * (a0 * x0) = (a0 * a1) * (x0 * x1) := by rw [swap4c, Int.mul_comm a1 a0]
  have h02 : (a0 * x0) * (a2 * x2) = (a0 * a2) * (x0 * x2) := swap4 _ _ _ _
  have h20 : (a2 * x2) * (a0 * x0) = (a0 * a2) * (x0 * x2) := by rw [swap4c, Int.mul_comm a2 a0]
  have h03 : (a0 * x0) * (a3 * x3) = (a0 * a3) * (x0 * x3) := swap4 _ _ _ _
  have h30 : (a3 * x3) * (a0 * x0) = (a0 * a3) * (x0 * x3) := by rw [swap4c, Int.mul_comm a3 a0]
  have h11 : (a1 * x1) * (a1 * x1) = (a1 * a1) * (x1 * x1) := swap4 _ _ _ _
  have h12 : (a1 * x1) * (a2 * x2) = (a1 * a2) * (x1 * x2) := swap4 _ _ _ _
  have h21 : (a2 * x2) * (a1 * x1) = (a1 * a2) * (x1 * x2) := by rw [swap4c, Int.mul_comm a2 a1]
  have h13 : (a1 * x1) * (a3 * x3) = (a1 * a3) * (x1 * x3) := swap4 _ _ _ _
  have h31 : (a3 * x3) * (a1 * x1) = (a1 * a3) * (x1 * x3) := by rw [swap4c, Int.mul_comm a3 a1]
  have h22 : (a2 * x2) * (a2 * x2) = (a2 * a2) * (x2 * x2) := swap4 _ _ _ _
  have h23 : (a2 * x2) * (a3 * x3) = (a2 * a3) * (x2 * x3) := swap4 _ _ _ _
  have h32 : (a3 * x3) * (a2 * x2) = (a2 * a3) * (x2 * x3) := by rw [swap4c, Int.mul_comm a3 a2]
  have h33 : (a3 * x3) * (a3 * x3) = (a3 * a3) * (x3 * x3) := swap4 _ _ _ _
  have s10 : (s1 * x1) * (t0 * x0) = (s1 * t0) * (x0 * x1) := swap4c _ _ _ _
  have s20 : (s2 * x2) * (t0 * x0) = (s2 * t0) * (x0 * x2) := swap4c _ _ _ _
  have s30 : (s3 * x3) * (t0 * x0) = (s3 * t0) * (x0 * x3) := swap4c _ _ _ _
  have s11 : (s1 * x1) * (t1 * x1) = (s1 * t1) * (x1 * x1) := swap4 _ _ _ _
  have s12 : (s1 * x1) * (t2 * x2) = (s1 * t2) * (x1 * x2) := swap4 _ _ _ _
  have s21 : (s2 * x2) * (t1 * x1) = (s2 * t1) * (x1 * x2) := swap4c _ _ _ _
  have s13 : (s1 * x1) * (t3 * x3) = (s1 * t3) * (x1 * x3) := swap4 _ _ _ _
  have s31 : (s3 * x3) * (t1 * x1) = (s3 * t1) * (x1 * x3) := swap4c _ _ _ _
  have s22 : (s2 * x2) * (t2 * x2) = (s2 * t2) * (x2 * x2) := swap4 _ _ _ _
  have s23 : (s2 * x2) * (t3 * x3) = (s2 * t3) * (x2 * x3) := swap4 _ _ _ _
  have s32 : (s3 * x3) * (t2 * x2) = (s3 * t2) * (x2 * x3) := swap4c _ _ _ _
  have s33 : (s3 * x3) * (t3 * x3) = (s3 * t3) * (x3 * x3) := swap4 _ _ _ _
  rw [h00, h01, h10, h02, h20, h03, h30, h11, h12, h21, h13, h31, h22, h23, h32, h33,
      s10, s20, s30, s11, s12, s21, s13, s31, s22, s23, s32, s33]
  have k01 : 2 * a0 * a1 * (x0 * x1) = a0 * a1 * (x0 * x1) + a0 * a1 * (x0 * x1) := by
    rw [Int.mul_assoc 2 a0 a1]; exact mul2 _ _
  have k02 : 2 * a0 * a2 * (x0 * x2) = a0 * a2 * (x0 * x2) + a0 * a2 * (x0 * x2) := by
    rw [Int.mul_assoc 2 a0 a2]; exact mul2 _ _
  have k03 : 2 * a0 * a3 * (x0 * x3) = a0 * a3 * (x0 * x3) + a0 * a3 * (x0 * x3) := by
    rw [Int.mul_assoc 2 a0 a3]; exact mul2 _ _
  have k12 : 2 * a1 * a2 * (x1 * x2) = a1 * a2 * (x1 * x2) + a1 * a2 * (x1 * x2) := by
    rw [Int.mul_assoc 2 a1 a2]; exact mul2 _ _
  have k13 : 2 * a1 * a3 * (x1 * x3) = a1 * a3 * (x1 * x3) + a1 * a3 * (x1 * x3) := by
    rw [Int.mul_assoc 2 a1 a3]; exact mul2 _ _
  have k23 : 2 * a2 * a3 * (x2 * x3) = a2 * a3 * (x2 * x3) + a2 * a3 * (x2 * x3) := by
    rw [Int.mul_assoc 2 a2 a3]; exact mul2 _ _
  rw [k01, k02, k03, k12, k13, k23]
  omega
