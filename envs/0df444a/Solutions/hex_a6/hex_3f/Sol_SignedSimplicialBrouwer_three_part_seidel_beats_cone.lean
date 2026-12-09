-- Prove2me | solution 1 for SignedSimplicialBrouwer.three_part_seidel_beats_cone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:57:23.718722+00:00
-- url     : https://prove2.me/submissions/c0fc9ff2-658d-40f7-b777-e9d9158ea293

theorem solution (t : Int) (ht : 2 ≤ t) :
    let r := 3 * t - 2
    3 * (7 * t - 4) = 7 * r + 2 ∧ (7 * t - 4) > 2 * r + 1 := by
  constructor
  · grind
  · omega
