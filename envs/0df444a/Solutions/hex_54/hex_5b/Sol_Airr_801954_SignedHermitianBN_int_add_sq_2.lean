-- Prove2me | solution 2 for Airr_801954.SignedHermitianBN.int_add_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:06:23.335386+00:00
-- url     : https://prove2.me/submissions/0c8e92fc-22ca-40e3-af4c-e7ded89649c1

theorem solution (a b : Int) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
  rw [Int.mul_add, Int.add_mul, Int.add_mul, Int.mul_comm b a]
  omega
