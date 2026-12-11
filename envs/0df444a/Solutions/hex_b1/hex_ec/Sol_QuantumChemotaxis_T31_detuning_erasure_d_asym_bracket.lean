-- Prove2me | solution 1 for QuantumChemotaxis.T31_detuning_erasure_d_asym_bracket
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:05:33.358158+00:00
-- url     : https://prove2.me/submissions/62e61ec2-d8b7-487a-be91-a7ab549d8263

theorem solution :
    (4 * 1000 * 1000000 > 3444 * (1000000 + 401 * 401)) ∧
    (4 * 1000 * 1000000 < 3443 * (1000000 + 403 * 403)) := by
  decide
