-- Prove2me | solution 1 for SignedSimplicialBrouwer.cone_brouwer_excess_formula
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:55:26.540838+00:00
-- url     : https://prove2.me/submissions/4a5384a8-398f-42c0-be01-487ad40c5e46

theorem solution (r k : Int) :
    k * (k + 1) + 2 * (r - 1) * k = k * (k + 2 * r - 1) := by
  grind
