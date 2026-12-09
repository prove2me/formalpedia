-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.cert_n6_icosahedral_beats_all_ordinary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:53:20.523194+00:00
-- url     : https://prove2.me/submissions/1468382d-e7c4-4fa6-aa40-78baf521ae5e

theorem solution :
    (38 ^ 2 < 40 ^ 2 ∧ 40 ^ 2 < 9 * (36 * 5)) ∧
    ((13416405 : Nat) ^ 2 < 180 * 1000000 ^ 2 ∧ 180 * 1000000 ^ 2 < (13416415 : Nat) ^ 2) := by
  decide
