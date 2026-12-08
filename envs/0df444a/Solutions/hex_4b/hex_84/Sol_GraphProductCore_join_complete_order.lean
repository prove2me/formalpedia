-- Prove2me | solution 1 for GraphProductCore.join_complete_order
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:42:23.759679+00:00
-- url     : https://prove2.me/submissions/ad34a9aa-88be-4e57-adaf-e97d03d84bb3

theorem solution (n m : Nat) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n - 1) + (m - 1) + 2 = n + m := by
  omega
