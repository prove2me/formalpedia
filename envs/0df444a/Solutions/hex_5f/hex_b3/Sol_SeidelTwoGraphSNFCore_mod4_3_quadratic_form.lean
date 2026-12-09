-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.mod4_3_quadratic_form
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:52:48.783877+00:00
-- url     : https://prove2.me/submissions/9d0012ea-ce4b-4c8b-939b-53259382b492

theorem solution (k : Nat) :
    ((4 * k + 3) * (4 * k + 2)) % 4 = 2 := by
  have h1 : (4 * k + 3) * (4 * k + 2) = 16 * (k * k) + 20 * k + 6 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have ha : 4 * k * (4 * k) = 16 * (k * k) := by
      rw [Nat.mul_assoc 4 k (4 * k), Nat.mul_left_comm k 4 k, ← Nat.mul_assoc 4 4 (k * k)]
    omega
  rw [h1]
  omega
