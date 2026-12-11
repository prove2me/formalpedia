-- Prove2me | solution 2 for QuantumSchrijver.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:42:02.257771+00:00
-- url     : https://prove2.me/submissions/876c3662-2555-4c32-96ab-88a658f3bab3

theorem solution (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg hneg hneg
