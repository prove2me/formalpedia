-- Prove2me | solution 1 for SpectralBraess.degeneracy_constant_rationalization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:05:11.693203+00:00
-- url     : https://prove2.me/submissions/69c77c0a-6bc9-486e-bdeb-4db1f9c05fe5

theorem solution (d r S : Int) (hS : S * S = d * (d + r)) :
    (r + d + S) * (d + r - S) = r * (d + r) := by
  have h1 : r + d + S = (d + r) + S := by omega
  rw [h1]
  have hdiff : ((d + r) + S) * ((d + r) - S) = (d + r) * (d + r) - S * S := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm S (d + r)]; omega
  rw [hdiff, hS]
  rw [Int.add_mul]
  omega
