-- Prove2me | solution 2 for SchmidtHolonomyMatching.T18_takagi_fixed_vector_real
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:36:35.8881+00:00
-- url     : https://prove2.me/submissions/72ffe98d-f3fb-4d49-9a3d-7531b00a6be8

theorem solution (a v : Int) (ha : a * a = 1) :
    a * (v + a * v) = v + a * v := by
  rw [Int.mul_add, ← Int.mul_assoc, ha, Int.one_mul, Int.add_comm]
