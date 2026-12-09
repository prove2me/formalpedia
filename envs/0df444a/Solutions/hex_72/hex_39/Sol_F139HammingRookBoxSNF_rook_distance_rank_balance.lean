-- Prove2me | solution 1 for F139HammingRookBoxSNF.rook_distance_rank_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:35:06.291214+00:00
-- url     : https://prove2.me/submissions/b4de474d-0a6a-4e1c-bfb3-cce8ae216036

theorem solution (m n : Int) :
    (m + n - 1) + (m - 1) * (n - 1) = m * n := by
  have h1 : (m - 1) * (n - 1) = m * n - m - n + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  omega
