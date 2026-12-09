-- Prove2me | solution 1 for F141CayleySymAltSNF.bs_rank_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:19:03.857537+00:00
-- url     : https://prove2.me/submissions/26061339-008f-4788-afb3-a74e08492cac

theorem solution (n : Int) :
    2 * (n * (n - 1) + 2) = 2 * (n * (n - 1)) + 4 := by
  omega
