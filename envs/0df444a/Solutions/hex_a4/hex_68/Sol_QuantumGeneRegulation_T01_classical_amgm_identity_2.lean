-- Prove2me | solution 2 for QuantumGeneRegulation.T01_classical_amgm_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:02:40.267423+00:00
-- url     : https://prove2.me/submissions/bb039cdd-d18d-4bb3-8af4-bee9628a4bb5

theorem solution (a : Int) :
    (a + 1) * (a + 1) - 4 * a = (a - 1) * (a - 1) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]
  omega
