-- Prove2me | solution 1 for ExtremalPolynomialGeometry.legendre_markov_det_factor_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:36:57.805466+00:00
-- url     : https://prove2.me/submissions/6c93880f-bcbe-440a-83d4-4a19f8c2466f

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution :
    ∀ n : Nat, legDetRec n = (2 * n + 1) * (oddDoubleFact n) ^ 2
  | 0 => rfl
  | n + 1 => by
    have ih := solution n
    simp only [legDetRec, oddDoubleFact]
    rw [ih]
    grind
