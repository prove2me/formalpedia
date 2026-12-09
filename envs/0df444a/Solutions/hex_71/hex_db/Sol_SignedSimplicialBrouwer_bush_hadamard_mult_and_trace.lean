-- Prove2me | solution 1 for SignedSimplicialBrouwer.bush_hadamard_mult_and_trace
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:19.915302+00:00
-- url     : https://prove2.me/submissions/060f1e2b-dbba-4d45-accc-e626f51cb81e


theorem solution (q t : Int) :
    let r := q * q * t - 2
    q * (q + 1) + q * (q - 1) = 2 * q * q
    ∧ q * (q + 1) * (r + q * t) + 2 * q * q * (t - 1) * r + q * (q - 1) * (r - q * t)
      = 2 * q * q * t * (r + 1) := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
