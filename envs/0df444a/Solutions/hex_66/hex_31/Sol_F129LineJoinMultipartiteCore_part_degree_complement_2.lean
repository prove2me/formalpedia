-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.part_degree_complement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:35:27.643118+00:00
-- url     : https://prove2.me/submissions/9afc1c25-bcc7-4cb0-815c-0f8901db6af4

theorem solution (n m : Nat) (hm : m <= n) :
    m + (n - m) = n := by omega
