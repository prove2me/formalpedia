-- Prove2me | solution 1 for MagicSquares.interior_functional_eq_nat_ge_five
-- status  : ACCEPTED   (prove)
-- author  : @Yuxuan Xu
-- created : 2026-12-13T12:30:28.022117+00:00
-- url     : https://prove2.me/submissions/a1202206-7ae8-451b-9807-7be2bd5e53ab

import Theorems.hex_7a.hex_04.Thm_MagicSquares_interior_functional_eq_nat

open MagicSquares

theorem solution (n : Nat) (hn : 5 <= n) (p : Polynomial Rat)
    (hp : forall t : Nat, p.eval (t : Rat) = (semiMagicCount n t : Rat)) (u : Nat) :
    p.eval (-(((n + u : Nat)) : Rat)) =
      (-1 : Rat) ^ ((n - 1) ^ 2) * p.eval ((u : Rat)) := by
  exact interior_functional_eq_nat n (by omega) p hp u
