-- Prove2me | solution 1 for GraphProductCore.cone_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:43:00.666511+00:00
-- url     : https://prove2.me/submissions/f47c5dd4-a6e8-45fd-93c4-729687f427b6

theorem solution (m : Nat) (hm : 1 ≤ m) :
    1 + (m - 1) + 1 = 1 + m := by
  omega
