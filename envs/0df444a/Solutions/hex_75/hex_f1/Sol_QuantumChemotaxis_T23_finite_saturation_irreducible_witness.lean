-- Prove2me | solution 1 for QuantumChemotaxis.T23_finite_saturation_irreducible_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:03:40.779744+00:00
-- url     : https://prove2.me/submissions/63699187-8492-4614-9e76-2f4f1c0e7fbf

theorem solution :
    1361 * 513 > 320 * 2048 ∧ 1361 * 513 = 698193 ∧ 320 * 2048 = 655360 := by
  refine ⟨by omega, by omega, by omega⟩
