-- Prove2me | solution 1 for QuantumEpigenetics.sq_sub_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:58:42.674312+00:00
-- url     : https://prove2.me/submissions/3371e802-db50-4a14-8b06-818e92244c12

theorem solution (a b : Int) : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]
  omega
