-- Prove2me | solution 2 for FrechetJordanPetzMlsi.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:36:07.824454+00:00
-- url     : https://prove2.me/submissions/933d6cdb-71d7-4203-9a34-3ac146a937ea

theorem solution (x : Int) : 0 <= x * x := by
  by_cases h : 0 <= x
  · exact Int.mul_nonneg h h
  · have hn : 0 <= -x := by omega
    have hm : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq] at hm
    exact hm
