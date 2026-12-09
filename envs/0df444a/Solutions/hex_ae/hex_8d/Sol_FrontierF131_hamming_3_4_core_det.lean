-- Prove2me | solution 1 for FrontierF131.hamming_3_4_core_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:47:31.94428+00:00
-- url     : https://prove2.me/submissions/d16f721f-4426-46d0-a753-db0ab0d04b8f

theorem solution :
    let delta := (4 - 1) * 4 * 4 + 4 * (4 - 1) * 4 + 4 * 4 * (4 - 1)
    delta = 144 ∧ 1 * 1 * 4 * 36 = 144 := by
  decide
