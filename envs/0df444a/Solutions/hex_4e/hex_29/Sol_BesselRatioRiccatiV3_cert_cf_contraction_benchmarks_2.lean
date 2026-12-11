-- Prove2me | solution 2 for BesselRatioRiccatiV3.cert_cf_contraction_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:33:37.587124+00:00
-- url     : https://prove2.me/submissions/f19c17d6-2dba-437a-9b0d-54db884b02de

theorem solution :
    -- (nu=0, x=2): kappa = 4 / (4 + 4) = 1/2 < 1
    ((2 : Int) ^ 2 * 2 = ((2 * 0 + 2) ^ 2 + 2 ^ 2)) ∧
    -- (nu=1/2, x=3): kappa = 9 / (9 + 9) = 1/2 < 1
    ((3 : Int) ^ 2 * 2 = ((2 * 1 + 2 * 2) / 2) ^ 2 + 3 ^ 2) ∧
    -- (nu=1, x=4): kappa = 16 / (16 + 16) = 1/2 < 1
    ((4 : Int) ^ 2 * 2 = ((2 * 1 + 2) ^ 2 + 4 ^ 2)) := by
  decide
