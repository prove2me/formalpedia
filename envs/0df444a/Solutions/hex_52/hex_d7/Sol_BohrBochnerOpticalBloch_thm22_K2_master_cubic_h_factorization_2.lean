-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm22_K2_master_cubic_h_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:42:17.203154+00:00
-- url     : https://prove2.me/submissions/4fca05cd-8f7b-4a92-bc8c-301000ce7db2

theorem solution (g h k : Int) :
    8 * g * g * g * h * h - 16 * g * g * h * h * k - 4 * g * g * h * h +
    32 * g * h * h * k - 16 * g * h * h - 16 * h * h * k + 12 * h * h =
    4 * h * h * (g - 1) * (g - 1) * (2 * g + 3 - 4 * k) := by
  grind
