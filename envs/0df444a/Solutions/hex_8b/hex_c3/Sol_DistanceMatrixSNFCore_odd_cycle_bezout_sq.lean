-- Prove2me | solution 1 for DistanceMatrixSNFCore.odd_cycle_bezout_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:47:54.186853+00:00
-- url     : https://prove2.me/submissions/7487ced6-5957-409d-a8cd-3085873b1b31

theorem solution (r : Nat) :
    4 * (r * (r + 1)) + 1 = (2 * r + 1) * (2 * r + 1) := by
  have hL : 4 * (r * (r + 1)) = 4 * (r * r) + 4 * r := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
  have hR : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    have h1 : 2 * r * (2 * r) = 4 * (r * r) := by
      rw [Nat.mul_assoc 2 r (2 * r), Nat.mul_left_comm r 2 r, ← Nat.mul_assoc 2 2 (r * r)]
    omega
  omega
