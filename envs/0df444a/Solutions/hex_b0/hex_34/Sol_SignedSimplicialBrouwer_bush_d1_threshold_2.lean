-- Prove2me | solution 2 for SignedSimplicialBrouwer.bush_d1_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:58:58.465204+00:00
-- url     : https://prove2.me/submissions/3243ec84-4a07-492f-9ca6-730eea7c6114

theorem solution (t : Int) (ht : 2 ≤ t) :
    let r := 4 * t - 2
    4 * (2 - 1) * (r + 2) > 2 * (2 + 1) * (2 * 2 + 2 - 2) := by
  omega
