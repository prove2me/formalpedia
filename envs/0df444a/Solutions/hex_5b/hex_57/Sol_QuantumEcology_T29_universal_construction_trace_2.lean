-- Prove2me | solution 2 for QuantumEcology.T29_universal_construction_trace
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:20:07.861037+00:00
-- url     : https://prove2.me/submissions/e5079a3e-8e27-4b38-90a2-c0b4839e9280

theorem solution (d : Int) :
    d * 1 + d * (d - 1) * 1 = d * d := by
  rw [Int.mul_one, Int.mul_one, Int.mul_sub, Int.mul_one]
  omega
