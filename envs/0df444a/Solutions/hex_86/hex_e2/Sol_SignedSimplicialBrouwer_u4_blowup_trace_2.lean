-- Prove2me | solution 2 for SignedSimplicialBrouwer.u4_blowup_trace
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:57:40.331318+00:00
-- url     : https://prove2.me/submissions/a42f9d9c-418d-46ce-b58f-ea3580c2cbf8

theorem solution (t : Int) :
    let r := 4 * t - 2
    2 * (r + t) + (4 * t - 4) * r + 2 * (r + t) = 4 * t * (r + 1) := by
  grind
