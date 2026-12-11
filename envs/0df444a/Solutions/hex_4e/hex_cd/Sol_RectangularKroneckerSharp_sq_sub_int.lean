-- Prove2me | solution 1 for RectangularKroneckerSharp.sq_sub_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:56:39.62004+00:00
-- url     : https://prove2.me/submissions/a14233df-dbc1-4cf2-a3c1-d514b04fe297

theorem solution (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  omega
