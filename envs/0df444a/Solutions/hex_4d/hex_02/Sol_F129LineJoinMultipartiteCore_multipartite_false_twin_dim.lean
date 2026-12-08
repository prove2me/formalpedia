-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.multipartite_false_twin_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:24:45.496489+00:00
-- url     : https://prove2.me/submissions/835645cd-da2c-47cd-9edf-edb5f5b5f282

theorem solution (m : Nat) (hm : 2 <= m) :
    (m - 2) + 2 = m := by omega
