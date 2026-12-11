-- Prove2me | solution 1 for PathJoinMonoid.T01_mat_mul_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:28:20.848984+00:00
-- url     : https://prove2.me/submissions/b8140e4c-e834-4d4c-8a14-8b73f3cd0950

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem solution (x y z : Mat2) : mul (mul x y) z = mul x (mul y z) := by
  rcases x with ⟨a1, b1, c1, d1⟩
  rcases y with ⟨a2, b2, c2, d2⟩
  rcases z with ⟨a3, b3, c3, d3⟩
  simp only [mul, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
  · rw [Int.add_mul, Int.add_mul, Int.mul_add, Int.mul_add,
        Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    omega
