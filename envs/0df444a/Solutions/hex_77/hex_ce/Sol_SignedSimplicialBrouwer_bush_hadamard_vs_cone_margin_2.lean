-- Prove2me | solution 2 for SignedSimplicialBrouwer.bush_hadamard_vs_cone_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:58:46.785828+00:00
-- url     : https://prove2.me/submissions/45ca316f-e8b9-495d-b3f6-416f56c303b5

theorem solution (q r : Int) :
    let two_kd := q * (q + 1)
    4 * ((two_kd + q - 1) * r + 2 * (q - 1)) - (4 * two_kd * r + two_kd * (two_kd - 2))
    = 4 * (q - 1) * (r + 2) - q * (q + 1) * (q * q + q - 2) := by
  grind
