-- Prove2me | solution 1 for SignedSimplicialBrouwer.bush_d1_threshold
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:26.533013+00:00
-- url     : https://prove2.me/submissions/6c7683f7-624d-4a0f-baaf-35a5ea869c9c


theorem solution (t : Int) (ht : 2 ≤ t) :
    let r := 4 * t - 2
    4 * (2 - 1) * (r + 2) > 2 * (2 + 1) * (2 * 2 + 2 - 2) := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
