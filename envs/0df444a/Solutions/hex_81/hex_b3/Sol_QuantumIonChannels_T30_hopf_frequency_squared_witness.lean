-- Prove2me | solution 1 for QuantumIonChannels.T30_hopf_frequency_squared_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:21:59.909584+00:00
-- url     : https://prove2.me/submissions/c3535ec4-c866-431d-bf4c-ee9d24b61e20

theorem solution :
    (5 * 1 - 2 * 1) = 3 ∧ 2 * 5 * 5 = 50 := by
  refine ⟨by decide, by decide⟩
