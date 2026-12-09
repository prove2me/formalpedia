-- Prove2me | solution 1 for SignlessIncidenceSNFCore.incidence_zero_tail
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:04:02.715079+00:00
-- url     : https://prove2.me/submissions/190bd47d-f0d0-41c8-87da-fe0ef8d8d71d

theorem solution (min_mn r : Nat) (h : r ≤ min_mn) :
    r + (min_mn - r) = min_mn := by omega
