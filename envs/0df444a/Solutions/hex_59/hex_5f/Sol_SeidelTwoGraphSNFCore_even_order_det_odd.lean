-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.even_order_det_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:52:32.023419+00:00
-- url     : https://prove2.me/submissions/f38c3824-817a-4703-b4ce-6098e7e27e07

theorem solution (m : Nat) (hm : m ≥ 1) :
    (2 * m - 1) % 2 = 1 := by
  omega
