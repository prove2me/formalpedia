-- Prove2me | solution 1 for FrontierF134.cp_adj_dim_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:21:52.098811+00:00
-- url     : https://prove2.me/submissions/cb541a8a-c072-429d-9b45-a1c085b147d4

theorem solution (n : Nat) (hn : 1 ≤ n) :
    (n - 1) + 1 + n = 2 * n := by omega
