-- Prove2me | solution 1 for QuantumEcology.T19_witness_resource_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:17:58.02739+00:00
-- url     : https://prove2.me/submissions/30493b4f-97d6-4007-88fa-c8184e225d57

theorem solution :
    let r0_10 : Int := (10 + 11 + 12 + 13) / 2
    let Sx_10 : Int := 10 + 11 - 12 - 13
    let Sy_10 : Int := 10 - 11 + 12 - 13
    let Sz_10 : Int := 10 - 11 - 12 + 13
    r0_10 = 23 ∧ Sx_10 = -4 ∧ Sy_10 = -2 ∧ Sz_10 = 0 ∧
    4 * (r0_10 * r0_10) - 3 * (Sx_10 * Sx_10 + Sy_10 * Sy_10 + Sz_10 * Sz_10) = 2056 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩
