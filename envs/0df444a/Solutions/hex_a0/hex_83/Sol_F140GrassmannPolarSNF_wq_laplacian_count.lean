-- Prove2me | solution 1 for F140GrassmannPolarSNF.wq_laplacian_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:14:34.857157+00:00
-- url     : https://prove2.me/submissions/6222b71e-ddb3-441d-a2ca-1e347e99136e

theorem solution (q : Int) :
    (q * (q * q + 1) + 2) + 2 * (q * q - 1) + 2 + (q * (q * q + 1) - 2) + 2
    = 2 * ((q + 1) * (q * q + 1)) := by
  have h1 : q * (q * q + 1) = q * (q * q) + q := by rw [Int.mul_add, Int.mul_one]
  have h2 : (q + 1) * (q * q + 1) = q * (q * q) + q * q + q + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  omega
