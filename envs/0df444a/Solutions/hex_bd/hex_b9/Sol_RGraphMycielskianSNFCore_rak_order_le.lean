-- Prove2me | solution 1 for RGraphMycielskianSNFCore.rak_order_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:46:00.756965+00:00
-- url     : https://prove2.me/submissions/800ef381-bc39-4162-875e-06f4b68000ac

theorem solution (n m k : Nat) (hn : 1 <= n) (hm : n - 1 <= m) (hc : m - (n - 1) <= n - 1) :
    m * (k - 1) + ((n - 1) - (m - (n - 1))) + (m - (n - 1)) + 1 = n + m * (k - 1) := by
  omega
