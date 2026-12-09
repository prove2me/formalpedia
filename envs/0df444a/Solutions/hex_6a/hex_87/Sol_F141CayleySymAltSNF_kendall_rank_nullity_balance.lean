-- Prove2me | solution 1 for F141CayleySymAltSNF.kendall_rank_nullity_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:22:58.768807+00:00
-- url     : https://prove2.me/submissions/7c6d4e5b-84b2-454f-b706-69eb947756f1

theorem solution (N m : Int) :
    (1 + m) + (N - m - 1) = N := by
  omega
