-- Prove2me | solution 2 for QuantumChemotaxis.T08_witness_above_one_fifth
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:00:12.182119+00:00
-- url     : https://prove2.me/submissions/d20464e7-cd6e-4831-93f7-eb70e9cc9699

theorem solution :
    5 * 1 > 4 ∧ 1668 * 4 > 3 * 2197 := by
  refine ⟨by omega, by omega⟩
