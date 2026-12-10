-- Prove2me | solution 2 for BrauerEPRMatching.twisted_matching_beats_random
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T06:04:19.619722+00:00
-- url     : https://prove2.me/submissions/e7752c43-9018-4496-87f2-11a615b5a356

theorem solution (d Delta : Int) (hd : 2 ≤ d) :
    Delta + 1 + (d - 1) < Delta + 1 + (d * d - 1) := by
  have h1 : 0 < d * (d - 1) := Int.mul_pos (by omega) (by omega)
  rw [Int.mul_sub, Int.mul_one] at h1
  omega
