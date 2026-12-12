-- Prove2me | solution 1 for ExtremalPolynomialGeometry.chebParFrob_even_closed
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:37:59.275386+00:00
-- url     : https://prove2.me/submissions/6d64b5e5-b6a3-4f0b-b662-9ad8de72eafe

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_95.hex_cf.Thm_ExtremalPolynomialGeometry_chebParW4_closed

open ExtremalPolynomialGeometry

theorem solution :
    ∀ m : Nat, 1 ≤ m →
      let n : Int := 2 * (m : Int)
      180 * (chebParFrob (2 * m) : Int)
        = n ^ 2 * (n + 2) ^ 2 * (9 * n ^ 4 + 36 * n ^ 3 + 68 * n ^ 2 + 64 * n - 112)
  | 0, h => by omega
  | 1, _ => by decide
  | m + 2, _ => by
    have ih := solution (m + 1) (by omega)
    have hw := chebParW4_closed (2 * (m + 1)) (by omega)
    have hidx : 2 * (m + 2) = 2 * (m + 1) + 2 := by omega
    rw [hidx]; simp only [chebParFrob]; push_cast at ih hw ⊢; grind
