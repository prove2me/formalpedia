-- Prove2me | solution 2 for SignedSimplicialBrouwer.bush_hadamard_mult_and_trace
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:58:13.461328+00:00
-- url     : https://prove2.me/submissions/f000e1e8-a07a-4490-87d3-8e41723ba240

theorem solution (q t : Int) :
    let r := q * q * t - 2
    q * (q + 1) + q * (q - 1) = 2 * q * q
    ∧ q * (q + 1) * (r + q * t) + 2 * q * q * (t - 1) * r + q * (q - 1) * (r - q * t)
      = 2 * q * q * t * (r + 1) := by
  constructor <;> grind
