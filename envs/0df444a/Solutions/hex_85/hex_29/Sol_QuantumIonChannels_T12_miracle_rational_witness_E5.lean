-- Prove2me | solution 1 for QuantumIonChannels.T12_miracle_rational_witness_E5
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:17:22.246525+00:00
-- url     : https://prove2.me/submissions/2d244a44-898c-4323-a5a3-90162a018dd0

theorem solution :
    ((-1 : Int) * (-1) * (-1) - 3 * 5 * ((-1) * (-1)) - 3 * 2 * (-1) + 5 * 2 = 0) ∧
    (2 * (1 * 1 * ((-1) * (-1) - 2 * 5 * (-1) - 2)) = 2 * ((2 + (-1) * (-1)) * (2 + (-1) * (-1)))) := by
  refine ⟨by decide, by decide⟩
