-- Prove2me | solution 1 for FrontierF131.mixed_hamming_6_6_10_15_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:47:48.555561+00:00
-- url     : https://prove2.me/submissions/1754a0d4-ca04-4fa1-8d6e-a45488ea99cb

theorem solution :
    let delta :=
      5 * 6 * 10 * 15 + 6 * 5 * 10 * 15 + 6 * 6 * 9 * 15 + 6 * 6 * 10 * 14
    delta = 18900 ∧ 1 * 1 * 1 * 6 * 3150 = 18900 := by
  decide
