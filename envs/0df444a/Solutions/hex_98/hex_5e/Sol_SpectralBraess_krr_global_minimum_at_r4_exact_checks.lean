-- Prove2me | solution 1 for SpectralBraess.krr_global_minimum_at_r4_exact_checks
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:06:40.285374+00:00
-- url     : https://prove2.me/submissions/3e835bc4-59ae-4147-a865-ad9ba8f3388c

theorem solution :
    (26 * 10000 < 510 * 510) ∧
    (509 * 509 < 26 * 10000) ∧
    (33 * 891 * 1000 < 12 * 891 * 891 + 20 * 1000000) ∧
    (6 * 1 * 1 + 10 = 16 * 1) := by
  decide
