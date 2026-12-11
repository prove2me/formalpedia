-- Prove2me | solution 1 for QuantumSynapticPlasticity.diff_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:47:45.026566+00:00
-- url     : https://prove2.me/submissions/88754837-13ba-46ab-a821-a49244ab26ac

theorem solution (x y : Int) : x * x - y * y = (x - y) * (x + y) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega
