-- Prove2me | solution 2 for QuantumEpidemiology.T30_waterfilling_rational_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:28:14.455306+00:00
-- url     : https://prove2.me/submissions/2863ef41-0a6c-4e7b-ab41-edd9798262c1

theorem solution :
    (1 + 4 = 5) ∧ (8 - 5 = 3) ∧ (2 * 3 = 6) ∧ (3 < 6) := by
  refine ⟨by omega, by omega, by omega, by omega⟩
