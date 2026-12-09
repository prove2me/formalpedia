-- Prove2me | solution 2 for SignedSimplicialBrouwer.three_part_seidel_beats_cone
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:23.935223+00:00
-- url     : https://prove2.me/submissions/40492e92-3007-4b5e-9b7a-323e2c31af08


theorem solution (t : Int) (ht : 2 ≤ t) :
    let r := 3 * t - 2
    3 * (7 * t - 4) = 7 * r + 2 ∧ (7 * t - 4) > 2 * r + 1 := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
