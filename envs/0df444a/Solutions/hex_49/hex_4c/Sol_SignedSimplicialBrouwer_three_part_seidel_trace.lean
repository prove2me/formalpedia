-- Prove2me | solution 1 for SignedSimplicialBrouwer.three_part_seidel_trace
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:57:07.071115+00:00
-- url     : https://prove2.me/submissions/8c73a049-355c-48fe-b605-ead93a54c007

theorem solution (t : Int) :
    2 * (5 * t - 2) + (3 * t - 3) * (3 * t - 2) + (2 * t - 2)
    = 3 * t * (3 * t - 1) := by
  grind
