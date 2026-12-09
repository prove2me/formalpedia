-- Prove2me | solution 1 for SignedSimplicialBrouwer.bush_hadamard_vs_cone_margin
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:21.155662+00:00
-- url     : https://prove2.me/submissions/ed693157-9f24-4dc3-a2a2-6a2f29acb880


theorem solution (q r : Int) :
    let two_kd := q * (q + 1)
    4 * ((two_kd + q - 1) * r + 2 * (q - 1)) - (4 * two_kd * r + two_kd * (two_kd - 2))
    = 4 * (q - 1) * (r + 2) - q * (q + 1) * (q * q + q - 2) := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
