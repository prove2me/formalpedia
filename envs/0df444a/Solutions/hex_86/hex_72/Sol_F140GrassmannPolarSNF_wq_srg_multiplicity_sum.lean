-- Prove2me | solution 1 for F140GrassmannPolarSNF.wq_srg_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:14:18.222397+00:00
-- url     : https://prove2.me/submissions/b1ce169a-fc10-40b7-ab9c-db30812f2186

theorem solution (q : Int) :
    q * (q + 1) * (q + 1) + q * (q * q + 1) + 2 = 2 * ((q + 1) * (q * q + 1)) := by
  have h1 : q * (q + 1) = q * q + q := by rw [Int.mul_add, Int.mul_one]
  have h2 : (q * q + q) * (q + 1) = q * (q * q) + 2 * (q * q) + q := by
    rw [Int.mul_add, Int.mul_one, Int.add_mul, Int.mul_assoc]
    omega
  have h3 : q * (q * q + 1) = q * (q * q) + q := by rw [Int.mul_add, Int.mul_one]
  have hm : (q + 1) * (q * q + 1) = q * (q * q) + q * q + q + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  rw [h1, h2, h3, hm]
  omega
