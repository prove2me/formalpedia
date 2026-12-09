-- Prove2me | solution 1 for GromovDistanceSNFCore.coprime_odd_tree_mult_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T02:06:41.459418+00:00
-- url     : https://prove2.me/submissions/12b9bfea-dcbe-4fd5-a816-a765088143e7

theorem solution (m : Nat) (hm : 3 <= m) :
    2 + (m - 3) + 1 + 1 = m + 1 := by
  omega
