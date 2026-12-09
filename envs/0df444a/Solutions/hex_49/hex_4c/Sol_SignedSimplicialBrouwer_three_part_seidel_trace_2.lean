-- Prove2me | solution 2 for SignedSimplicialBrouwer.three_part_seidel_trace
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:14.824818+00:00
-- url     : https://prove2.me/submissions/66f0aa3a-305a-4471-8407-2a56a15e8f54


theorem solution (t : Int) :
    2 * (5 * t - 2) + (3 * t - 3) * (3 * t - 2) + (2 * t - 2)
    = 3 * t * (3 * t - 1) := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
