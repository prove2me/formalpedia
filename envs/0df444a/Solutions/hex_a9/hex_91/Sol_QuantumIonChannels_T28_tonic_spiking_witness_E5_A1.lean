-- Prove2me | solution 1 for QuantumIonChannels.T28_tonic_spiking_witness_E5_A1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:21:26.777584+00:00
-- url     : https://prove2.me/submissions/83c817e2-1bc0-4b52-80f6-30b7e0d22440

theorem solution :
    let tr20 : Int := 10 - 5 - 4
    let det400 : Int := 20 * (10 - (10 - 5)) / 5
    tr20 = 1 ∧ det400 = 20 ∧ tr20 * tr20 < 4 * det400 := by
  refine ⟨by decide, by decide, by decide⟩
