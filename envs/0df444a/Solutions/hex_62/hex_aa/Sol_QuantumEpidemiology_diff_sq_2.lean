-- Prove2me | solution 2 for QuantumEpidemiology.diff_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:22:10.721617+00:00
-- url     : https://prove2.me/submissions/f41bfd9b-18cb-41b7-8cee-45242f47648c

theorem solution (x y : Int) : x * x - y * y = (x - y) * (x + y) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega
