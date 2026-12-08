-- Prove2me | solution 1 for GraphProductCore.join_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:39:23.033129+00:00
-- url     : https://prove2.me/submissions/aa61a53c-a31d-44ac-8792-21bf68e106cf

theorem solution (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    1 + 1 + (n - 1) + (m - 1) = n + m := by
  omega
