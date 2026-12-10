-- Prove2me | solution 2 for BrauerEPRMatching.mul_reassoc4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:55:13.543506+00:00
-- url     : https://prove2.me/submissions/c2409087-834f-408c-ab75-23988a66f785

theorem solution (a b c d : Int) :
    (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [Int.mul_assoc a b (c * d), ← Int.mul_assoc b c d, Int.mul_comm b c,
      Int.mul_assoc c b d, ← Int.mul_assoc a c (b * d)]
