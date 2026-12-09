-- Prove2me | solution 1 for SignedSimplicialBrouwer.pg2_signless_k1_saturation
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:28.04821+00:00
-- url     : https://prove2.me/submissions/d106cd59-301c-4d4b-be0d-bee4c29bbf7f


theorem solution (q : Int) :
    (q + 1) * (q + 1) = (q * q + q + 1) + q := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
