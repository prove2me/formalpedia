-- Prove2me | solution 1 for fermat_prime_finitude
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:34:40.162411+00:00
-- url     : https://prove2.me/submissions/434dd064-f66a-407a-9d1d-552692e871f3

import Mathlib
theorem solution :
    {n : ℕ | Nat.Prime (2 ^ (2 ^ n) + 1)}.Finite ∨
    {n : ℕ | Nat.Prime (2 ^ (2 ^ n) + 1)}.Infinite := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold Nat.Prime; try unfold Infinite; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
