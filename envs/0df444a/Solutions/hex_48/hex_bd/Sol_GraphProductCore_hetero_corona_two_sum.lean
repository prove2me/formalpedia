-- Prove2me | solution 1 for GraphProductCore.hetero_corona_two_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:43:28.459196+00:00
-- url     : https://prove2.me/submissions/a2193731-69b7-4e5b-95c4-374ba216ba1e

theorem solution (n1 n2 m1 m2 : Nat) :
    (n1 + n2) + (n1 * m1 + n2 * m2) = n1 * (m1 + 1) + n2 * (m2 + 1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one]
  omega
