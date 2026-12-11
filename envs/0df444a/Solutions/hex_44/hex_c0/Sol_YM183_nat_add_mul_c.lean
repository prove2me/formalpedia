-- Prove2me | solution 1 for YM183.nat_add_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:41:26.828761+00:00
-- url     : https://prove2.me/submissions/853fd440-3119-430e-b0a0-3d8cb9b5024b

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]
