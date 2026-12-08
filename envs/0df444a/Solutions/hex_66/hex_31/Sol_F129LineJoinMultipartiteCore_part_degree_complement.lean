-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.part_degree_complement
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:28:58.32876+00:00
-- url     : https://prove2.me/submissions/6e8150d7-c08b-4682-9a73-218fa5786fd3

theorem solution (n m : Nat) (hm : m <= n) :
    m + (n - m) = n := by
  omega
