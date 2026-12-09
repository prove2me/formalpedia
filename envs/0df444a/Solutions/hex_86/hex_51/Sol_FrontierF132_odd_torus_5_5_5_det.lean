-- Prove2me | solution 1 for FrontierF132.odd_torus_5_5_5_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:59:31.245786+00:00
-- url     : https://prove2.me/submissions/6e4ec447-8ab7-40d6-b7f5-1cc9f23fea5c

theorem solution :
    let delta := 6 * 5 * 5 + 5 * 6 * 5 + 5 * 5 * 6
    delta = 450 ∧ 5 * 90 = 450 := by
  decide
