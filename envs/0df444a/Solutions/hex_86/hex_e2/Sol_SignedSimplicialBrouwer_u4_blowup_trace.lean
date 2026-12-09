-- Prove2me | solution 1 for SignedSimplicialBrouwer.u4_blowup_trace
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:22.434987+00:00
-- url     : https://prove2.me/submissions/2d8830b4-a5ab-4d2f-8e60-cad1724f7ec8


theorem solution (t : Int) :
    let r := 4 * t - 2
    2 * (r + t) + (4 * t - 4) * r + 2 * (r + t) = 4 * t * (r + 1) := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
