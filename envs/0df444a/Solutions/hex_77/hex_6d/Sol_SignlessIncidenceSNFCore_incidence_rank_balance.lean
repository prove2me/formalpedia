-- Prove2me | solution 1 for SignlessIncidenceSNFCore.incidence_rank_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:03:51.231544+00:00
-- url     : https://prove2.me/submissions/d3cae904-962e-4cf8-8398-ccf8ad33db57

theorem solution (n cb co : Nat) (h : cb + co ≤ n) :
    (n - cb - co) + co + cb = n := by omega
