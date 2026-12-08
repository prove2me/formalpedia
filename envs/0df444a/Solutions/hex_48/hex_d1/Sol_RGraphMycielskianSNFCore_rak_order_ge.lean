-- Prove2me | solution 1 for RGraphMycielskianSNFCore.rak_order_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:46:21.908592+00:00
-- url     : https://prove2.me/submissions/21449c0d-f7a8-4886-b486-2a1fa634bdbe

theorem solution (n m k : Nat) (hn : 1 <= n) (hm : n - 1 <= m) (hc : n - 1 <= m - (n - 1)) (hk : 2 <= k) :
    (m * (k - 1) - ((m - (n - 1)) - (n - 1))) + ((m - (n - 1)) - (n - 1)) + (n - 1) + 1 = n + m * (k - 1) := by
  have hmk : m <= m * (k - 1) := by
    have hk1 : 1 <= k - 1 := by omega
    calc
      m = m * 1 := (Nat.mul_one m).symm
      _ <= m * (k - 1) := Nat.mul_le_mul_left m hk1
  omega
