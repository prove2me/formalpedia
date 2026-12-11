-- Prove2me | solution 1 for BkmEntropicCurvature.thm01_bkm_2x2_discriminant_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:17:30.875026+00:00
-- url     : https://prove2.me/submissions/ce6b89d0-123e-4075-b75e-8d49037210cf

theorem solution (h1 h2 w : Int) :
    h1 * h2 * ((h1 + h2) * (h1 + h2)) - (4 * h1 * h1 * h2 * h2 - (h2 - h1) * (h2 - h1) * w * w)
    = (h2 - h1) * (h2 - h1) * (h1 * h2 + w * w) := by
  grind
