-- Prove2me | solution 1 for YM218.star_conflict_clique_identities
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:50:38.954055+00:00
-- url     : https://prove2.me/submissions/d87a66ad-3564-49c7-8027-8c1bf2e78aad

theorem solution :
    20 + 13 + 11 + 11 + 8 + 7 + 10 + 8 + 7 + 4 + 4 + 10 + 9 + 7 + 5 + 5 + 4 + 5 + 4 + 4 + 4 = 160 ∧
    9 + 6 + 6 + 5 + 5 + 4 + 4 + 6 + 5 + 4 = 54 ∧
    54 * 2 < 160 ∧
    160 * 100 > 54 * 296 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · decide
  · decide
