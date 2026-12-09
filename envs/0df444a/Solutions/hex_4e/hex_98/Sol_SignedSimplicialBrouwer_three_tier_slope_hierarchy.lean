-- Prove2me | solution 1 for SignedSimplicialBrouwer.three_tier_slope_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T02:57:16.363659+00:00
-- url     : https://prove2.me/submissions/619a30cd-0f28-4f78-a489-25e44478f3a4


theorem solution :
    6 < 7 ∧ 5 * 5 < 9 * 3 ∧ 3 < 2 * 2 := by
  intros
  first | omega | decide | grind | (simp only []; grind)
#print axioms solution
