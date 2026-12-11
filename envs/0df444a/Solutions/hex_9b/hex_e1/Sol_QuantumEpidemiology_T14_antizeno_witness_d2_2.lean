-- Prove2me | solution 2 for QuantumEpidemiology.T14_antizeno_witness_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:24:03.217301+00:00
-- url     : https://prove2.me/submissions/6c66686c-2e84-4e47-b7e3-1d918ee25d9b

theorem solution :
    (4 * 1 * 0 = 0) ∧
    (4 * 1 * 1 = 2 * 1 * (1 + 1)) ∧
    (2 * (4 * 1 * 3) = 3 * (2 * 1 * (1 + 3))) := by
  refine ⟨by omega, by omega, by omega⟩
