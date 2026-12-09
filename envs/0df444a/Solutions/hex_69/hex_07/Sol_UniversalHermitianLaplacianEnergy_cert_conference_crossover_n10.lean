-- Prove2me | solution 1 for UniversalHermitianLaplacianEnergy.cert_conference_crossover_n10
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T16:53:37.326901+00:00
-- url     : https://prove2.me/submissions/036ba619-201e-4e43-8a57-2caab1600820

theorem solution :
    (729 * 3 > 64 * 16 ∧ 729 * 5 > 64 * 36 ∧ 729 * 7 > 64 * 64 ∧ 729 * 9 > 64 * 100) ∧
    (729 * 10 < 64 * 121) := by
  decide
