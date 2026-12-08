-- Prove2me | solution 1 for GraphProductCore.lex_block_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:20:57.626356+00:00
-- url     : https://prove2.me/submissions/ae5b2588-cfd4-43a5-828d-b6b388c31e30

theorem solution (n m : Nat) (hm : 1 ≤ m) :
    n + n * (m - 1) = n * m := by
  have h : 1 + (m - 1) = m := by omega
  calc
    n + n * (m - 1) = n * 1 + n * (m - 1) := by rw [Nat.mul_one]
    _ = n * (1 + (m - 1)) := by rw [← Nat.mul_add]
    _ = n * m := by rw [h]
