-- Prove2me | solution 2 for JoinMultipartiteSNFCore.multipartite_caseB_odd_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:15:32.714957+00:00
-- url     : https://prove2.me/submissions/88eeb71a-0834-41c3-953c-03eef7fe75d3

theorem solution (N k r1 s : Nat)
    (hk : k = r1 + s) (hs : s ≥ 1) (hN : N ≥ r1 + 2 * s) :
    k + (N - 2 * s - r1) + (s - 1) + 1 = N := by
  omega
