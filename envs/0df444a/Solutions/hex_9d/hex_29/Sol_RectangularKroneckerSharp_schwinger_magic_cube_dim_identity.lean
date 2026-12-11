-- Prove2me | solution 1 for RectangularKroneckerSharp.schwinger_magic_cube_dim_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:59:48.389863+00:00
-- url     : https://prove2.me/submissions/362fb08d-63f9-49ef-b267-b7cc9bbe7452

theorem solution (m : Int) :
    (m * (m * m) - 3 * (m - 1) - 1) - 3 * (m * (m - 1)) =
    m * (m * m) - 3 * (m * m) + 2 := by
  have e : m * (m - 1) = m * m - m := by rw [Int.mul_sub, Int.mul_one]
  omega
