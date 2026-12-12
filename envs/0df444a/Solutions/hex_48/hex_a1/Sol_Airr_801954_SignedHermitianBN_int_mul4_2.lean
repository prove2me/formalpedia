-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.int_mul4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:06:46.424766+00:00
-- url     : https://prove2.me/submissions/b23dab63-b63b-437f-aef2-dfab2f5e06af

theorem solution (a b c d : Int) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc, Int.mul_left_comm b c d, ← Int.mul_assoc]
