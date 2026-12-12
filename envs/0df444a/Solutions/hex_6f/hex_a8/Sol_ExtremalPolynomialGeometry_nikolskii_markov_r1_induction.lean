-- Prove2me | solution 1 for ExtremalPolynomialGeometry.nikolskii_markov_r1_induction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:35:20.437376+00:00
-- url     : https://prove2.me/submissions/5c6cb7f8-1ff6-4716-83e9-feae3dba0fdc

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution :
    ∀ n : Nat, 3 * nikSumR1 n = (n * (n + 1) * (n + 2)) ^ 2
  | 0 => rfl
  | n + 1 => by
    have ih := solution n
    simp only [nikSumR1]
    grind
