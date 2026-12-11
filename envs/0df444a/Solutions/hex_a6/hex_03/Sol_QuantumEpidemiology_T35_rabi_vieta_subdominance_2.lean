-- Prove2me | solution 2 for QuantumEpidemiology.T35_rabi_vieta_subdominance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:29:32.98918+00:00
-- url     : https://prove2.me/submissions/8105a31a-05ed-4eae-8b3a-b7355b8346d2

theorem solution (c mu0 : Int) (hlo : c < 2 * mu0) (hhi : mu0 < c) :
    0 < c - mu0 ∧ c - mu0 < mu0 := by
  refine ⟨by omega, by omega⟩
