-- Prove2me | solution 1 for TwinModuleCore.windmill_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:20:47.128057+00:00
-- url     : https://prove2.me/submissions/e4158eb0-c072-4a86-b210-416d7dd2f87d

theorem solution (c r m : Nat) (hc : 2 ≤ c) (hr : 2 ≤ r) (hm : 2 ≤ m) :
    r + (c - 2) + r * (m - 2) + (r - 2) + 3 + 1 = c + r * m := by
  have hrm : r * (m - 2) + 2 * r = r * m := by
    have h1 : m - 2 + 2 = m := by omega
    calc
      r * (m - 2) + 2 * r = r * (m - 2) + r * 2 := by rw [Nat.mul_comm 2 r]
      _ = r * (m - 2 + 2) := (Nat.mul_add r (m - 2) 2).symm
      _ = r * m := by rw [h1]
  omega
