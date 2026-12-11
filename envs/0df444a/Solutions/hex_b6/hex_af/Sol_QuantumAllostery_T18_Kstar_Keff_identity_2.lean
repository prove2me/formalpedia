-- Prove2me | solution 2 for QuantumAllostery.T18_Kstar_Keff_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:17:21.098987+00:00
-- url     : https://prove2.me/submissions/e2987a1b-a5a0-4fbb-9e0b-b300f8f76733

theorem solution (K gr gp : Int) :
    (K * gr + gp) + (K - 1) * gp = K * (gr + gp) := by
  simp only [Int.sub_mul, Int.mul_add, Int.one_mul]
  omega
