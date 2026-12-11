-- Prove2me | solution 1 for QuantumChemotaxis.T20_asymmetric_ceiling_continuity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:03:06.544079+00:00
-- url     : https://prove2.me/submissions/c6af8b6d-e0a9-466c-b048-a076a7e198ec

theorem solution :
    (9 - 1) * (27 * 4) = 9 * (32 * 3) ∧ 32 * 2 = 64 ∧ 27 * 4 = 108 := by
  refine ⟨by omega, by omega, by omega⟩
