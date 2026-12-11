-- Prove2me | solution 1 for QuantumChemotaxis.T04_anti_enaqt_witness_d2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:59:10.513617+00:00
-- url     : https://prove2.me/submissions/31a3a079-7597-402e-abf3-2b28ca6139d4

theorem solution :
    (4 * 6 < 5 * 5) ∧ (5 * 23 < 20 * 6) ∧
    ((1 * 1 + 4) * 5 = 25) ∧ ((2 * 2 + 4) * 6 = 48) := by
  refine ⟨by omega, by omega, by omega, by omega⟩
