-- Prove2me | solution 2 for SignedSimplicialBrouwer.pg2_signless_k1_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:59:54.455563+00:00
-- url     : https://prove2.me/submissions/0aad3db0-7827-4dcc-9d04-f3eb5213c0d7

theorem solution (q : Int) :
    (q + 1) * (q + 1) = (q * q + q + 1) + q := by
  grind
