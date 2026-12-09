-- Prove2me | solution 1 for SignedSimplicialBrouwer.bush_hadamard_excess
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:25.261037+00:00
-- url     : https://prove2.me/submissions/3ed63a54-f5b2-4b87-872a-d1f00dd90a41


theorem solution (q t : Int) :
    let r := q * q * t - 2
    let two_kd := q * (q + 1)
    two_kd * (r + q * t) - 2 * (q * q * t) = (two_kd + q - 1) * r + 2 * (q - 1) := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
