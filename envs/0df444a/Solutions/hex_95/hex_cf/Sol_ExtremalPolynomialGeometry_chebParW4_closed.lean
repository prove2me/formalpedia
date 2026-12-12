-- Prove2me | solution 1 for ExtremalPolynomialGeometry.chebParW4_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:37:25.987613+00:00
-- url     : https://prove2.me/submissions/c6632fb9-b2eb-4bbf-8123-a00a76709620

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution :
    ∀ n : Nat, 1 ≤ n →
      30 * (chebParW4 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * (3 * (n : Int) ^ 2 + 6 * (n : Int) - 4)
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := solution (n + 1) (by omega)
    simp only [chebParW4]; push_cast; grind
