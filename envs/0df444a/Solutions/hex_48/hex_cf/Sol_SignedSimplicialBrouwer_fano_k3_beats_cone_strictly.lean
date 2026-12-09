-- Prove2me | solution 1 for SignedSimplicialBrouwer.fano_k3_beats_cone_strictly
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:13.44712+00:00
-- url     : https://prove2.me/submissions/83301108-088d-434d-ac03-274aff6f53bc


theorem solution :
    17 * 100 > 41 * 41 ∧ 16 * 5 * 100 > 89 * 89 ∧ 70 + 41 + 89 = 200 := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
