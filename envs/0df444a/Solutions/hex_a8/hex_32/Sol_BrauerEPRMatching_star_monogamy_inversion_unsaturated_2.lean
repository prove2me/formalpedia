-- Prove2me | solution 2 for BrauerEPRMatching.star_monogamy_inversion_unsaturated
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:03:40.148577+00:00
-- url     : https://prove2.me/submissions/3b009ad5-ca59-4df6-a846-b50c610f4137

theorem solution (d k : Int) (hd : 3 ≤ d) (hk : 2 ≤ k) :
    k + d - 1 < d * k := by
  have h1 : 0 < (d - 1) * (k - 1) := Int.mul_pos (by omega) (by omega)
  have h2 : (d - 1) * (k - 1) = d * k - d - k + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_one, Int.one_mul]; omega
  omega
