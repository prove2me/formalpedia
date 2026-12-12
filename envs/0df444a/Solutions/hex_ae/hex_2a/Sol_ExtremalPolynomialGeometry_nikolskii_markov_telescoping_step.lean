-- Prove2me | solution 1 for ExtremalPolynomialGeometry.nikolskii_markov_telescoping_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:34:46.332113+00:00
-- url     : https://prove2.me/submissions/6426903f-609d-4799-a46d-feaf592b909e

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution (n r A : Int) :
    (n + r + 1) ^ 2 - (n - r) ^ 2 = (2 * r + 1) * (2 * n + 1) ∧
    ((n + r + 1) * A) ^ 2 - ((n - r) * A) ^ 2 = (2 * r + 1) * (2 * n + 1) * A ^ 2 := by
  exact ⟨by grind, by grind⟩
