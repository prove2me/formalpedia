-- Prove2me | solution 1 for GraphProductCore.blowup_decoupling_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:22:39.900509+00:00
-- url     : https://prove2.me/submissions/6f9358c0-6b5f-4109-ad65-05a0cc98778b

theorem solution (n m : Nat) (hm : 2 ≤ m) :
    n * (m - 2) + 2 * n = n * m := by
  have h : (m - 2) + 2 = m := by omega
  calc
    n * (m - 2) + 2 * n = n * (m - 2) + n * 2 := by rw [Nat.mul_comm 2 n]
    _ = n * ((m - 2) + 2) := by rw [← Nat.mul_add]
    _ = n * m := by rw [h]
