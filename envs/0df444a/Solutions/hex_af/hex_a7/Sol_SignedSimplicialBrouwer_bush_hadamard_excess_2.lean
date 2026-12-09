-- Prove2me | solution 2 for SignedSimplicialBrouwer.bush_hadamard_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:58:30.119097+00:00
-- url     : https://prove2.me/submissions/8821b42a-e092-42d1-af40-9872ddac3145

theorem solution (q t : Int) :
    let r := q * q * t - 2
    let two_kd := q * (q + 1)
    two_kd * (r + q * t) - 2 * (q * q * t) = (two_kd + q - 1) * r + 2 * (q - 1) := by
  grind
