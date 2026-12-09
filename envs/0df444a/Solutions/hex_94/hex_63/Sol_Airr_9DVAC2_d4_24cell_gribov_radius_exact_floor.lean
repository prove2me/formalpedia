-- Prove2me | solution 1 for Airr_9DVAC2.d4_24cell_gribov_radius_exact_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:46:26.678513+00:00
-- url     : https://prove2.me/submissions/266194a8-6ad9-4918-9aed-269172cc6e3c

theorem solution :
    -- 65 < (9 - 4*(484/1000)^2)^2  <=>  65 * 1000^4 < (9 * 1000^2 - 4 * 484^2)^2
    (65 * (1000 ^ 4) < (9 * (1000 ^ 2) - 4 * (484 ^ 2)) ^ 2) ∧
    -- And upper bound sqrt(u*) < 485/1000 <=> (9 * 1000^2 - 4 * 485^2)^2 < 65 * 1000^4
    ((9 * (1000 ^ 2) - 4 * (485 ^ 2)) ^ 2 < 65 * (1000 ^ 4)) := by
  decide
