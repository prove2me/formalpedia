-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.multipartite_adj_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:23:05.806885+00:00
-- url     : https://prove2.me/submissions/3975408f-11da-4a0d-bdc6-be99feb3d522

theorem solution (n a : Nat) (ha1 : 1 <= a) (han : a <= n) :
    (a - 1) + 1 + (n - a) = n := by omega
