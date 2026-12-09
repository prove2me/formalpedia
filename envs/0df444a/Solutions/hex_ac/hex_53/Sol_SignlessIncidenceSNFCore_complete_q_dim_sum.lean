-- Prove2me | solution 1 for SignlessIncidenceSNFCore.complete_q_dim_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:05:32.494138+00:00
-- url     : https://prove2.me/submissions/e144fe93-f93b-4858-9cae-86344944ccb3

theorem solution (a : Nat) (ha : 3 ≤ a) :
    1 + (a - 2) + 1 = a := by omega
