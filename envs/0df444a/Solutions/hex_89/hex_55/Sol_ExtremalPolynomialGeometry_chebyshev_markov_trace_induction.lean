-- Prove2me | solution 1 for ExtremalPolynomialGeometry.chebyshev_markov_trace_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:36:12.806957+00:00
-- url     : https://prove2.me/submissions/bc7508de-b711-43f1-bd1e-56efacc8fca1

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution :
    ∀ n : Nat, 2 * chebTrace n = (n * (n + 1)) ^ 2
  | 0 => rfl
  | n + 1 => by
    have ih := solution n
    simp only [chebTrace]
    grind
