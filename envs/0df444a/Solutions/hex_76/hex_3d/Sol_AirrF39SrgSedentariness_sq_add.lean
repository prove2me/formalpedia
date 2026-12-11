-- Prove2me | solution 1 for AirrF39SrgSedentariness.sq_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:28:56.694563+00:00
-- url     : https://prove2.me/submissions/aef43848-031d-45d6-b131-87b655e38eb8

theorem solution (x y : Nat) :
    (x + y) * (x + y) = x * x + 2 * x * y + y * y := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
  rw [Nat.mul_comm y x]
  rw [Nat.two_mul, Nat.add_mul]
  omega
