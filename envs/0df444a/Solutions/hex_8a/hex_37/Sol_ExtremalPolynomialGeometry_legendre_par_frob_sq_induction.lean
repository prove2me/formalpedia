-- Prove2me | solution 1 for ExtremalPolynomialGeometry.legendre_par_frob_sq_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:39:28.243588+00:00
-- url     : https://prove2.me/submissions/5be08869-6f16-4f83-891f-99a34606b3a9

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT
import Theorems.hex_70.hex_ba.Thm_ExtremalPolynomialGeometry_legParDiagWeightSum_int

open ExtremalPolynomialGeometry

theorem solution :
    ∀ n : Nat, 1 ≤ n →
      24 * (legParFrob4 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3)
          * ((n : Int) ^ 4 + 6 * (n : Int) ^ 3 + 19 * (n : Int) ^ 2 + 30 * (n : Int) - 20) ∧
      60 * (legParRayleigh2 n : Int)
        = (n : Int) * ((n : Int) + 1) * ((n : Int) + 2) * ((n : Int) + 3)
          * (2 * (n : Int) ^ 6 + 18 * (n : Int) ^ 5 + 65 * (n : Int) ^ 4
             + 120 * (n : Int) ^ 3 + 53 * (n : Int) ^ 2 - 138 * (n : Int) + 60)
  | 0, h => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | n + 3, _ => by
    have ih := solution (n + 1) (by omega)
    have hdw_int := legParDiagWeightSum_int n
    simp only [legParFrob4, legParRayleigh2]
    push_cast
    exact ⟨by grind, by grind⟩
