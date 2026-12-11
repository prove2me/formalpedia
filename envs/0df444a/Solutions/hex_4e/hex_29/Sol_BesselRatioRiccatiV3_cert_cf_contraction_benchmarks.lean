-- Prove2me | solution 1 for BesselRatioRiccatiV3.cert_cf_contraction_benchmarks
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:31:23.871971+00:00
-- url     : https://prove2.me/submissions/65d493a1-b518-4d25-ba98-a06b85224e4f

import Mathlib.Tactic.NormNum
theorem solution :
    -- (nu=0, x=2): kappa = 4 / (4 + 4) = 1/2 < 1
    ((2 : Int) ^ 2 * 2 = ((2 * 0 + 2) ^ 2 + 2 ^ 2)) ∧
    -- (nu=1/2, x=3): kappa = 9 / (9 + 9) = 1/2 < 1
    ((3 : Int) ^ 2 * 2 = ((2 * 1 + 2 * 2) / 2) ^ 2 + 3 ^ 2) ∧
    -- (nu=1, x=4): kappa = 16 / (16 + 16) = 1/2 < 1
    ((4 : Int) ^ 2 * 2 = ((2 * 1 + 2) ^ 2 + 4 ^ 2)) := by decide
