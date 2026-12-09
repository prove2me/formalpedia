-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.bipartite_seidel_det_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:55:08.901138+00:00
-- url     : https://prove2.me/submissions/b1014101-cf7e-419d-8084-479c075e0271

theorem solution (m1 m2 : Nat) (h1 : m1 ≥ 1) (h2 : m2 ≥ 1) :
    (2 * m1 - 1) * (2 * m2 - 1) + (m1 + m2 - 1) =
      m1 * (2 * m2 - 1) + m2 * (2 * m1 - 1) := by
  cases m1 with
  | zero => omega
  | succ a =>
    cases m2 with
    | zero => omega
    | succ b =>
      have hL : (2 * (a + 1) - 1) = 2 * a + 1 := by omega
      have hR : (2 * (b + 1) - 1) = 2 * b + 1 := by omega
      rw [hL, hR]
      have p1 : (2 * a + 1) * (2 * b + 1) = 4 * (a * b) + 2 * a + 2 * b + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have : 2 * a * (2 * b) = 4 * (a * b) := by
          rw [Nat.mul_assoc 2 a (2 * b), Nat.mul_left_comm a 2 b, ← Nat.mul_assoc 2 2 (a * b)]
        omega
      have p2 : (a + 1) * (2 * b + 1) = 2 * (a * b) + a + 2 * b + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have : a * (2 * b) = 2 * (a * b) := by rw [Nat.mul_left_comm]
        omega
      have p3 : (b + 1) * (2 * a + 1) = 2 * (a * b) + 2 * a + b + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        have : b * (2 * a) = 2 * (a * b) := by rw [Nat.mul_left_comm, Nat.mul_comm b a]
        omega
      omega
