-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm10_Bn_global_ordering_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:04:19.393569+00:00
-- url     : https://prove2.me/submissions/96e71440-1d8e-4e43-a58d-66c491ad169a

theorem solution (n : Int) (hn : 3 ≤ n) :
    10 * n - 17 > 2 * (n - 2) := by omega
