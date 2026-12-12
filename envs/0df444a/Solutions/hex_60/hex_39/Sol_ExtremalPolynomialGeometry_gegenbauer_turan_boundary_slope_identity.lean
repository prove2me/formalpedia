-- Prove2me | solution 1 for ExtremalPolynomialGeometry.gegenbauer_turan_boundary_slope_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:40:35.447989+00:00
-- url     : https://prove2.me/submissions/64e42611-df24-4880-96eb-0d3a99e6ad09

import Definitions.hex_be.hex_64.Def_ExtremalPolynomialGeometry_8ATAFT

open ExtremalPolynomialGeometry

theorem solution (n L : Int) :
    2 * (n * (n + 2 * L)) - (n - 1) * (n - 1 + 2 * L) - (n + 1) * (n + 1 + 2 * L) = -2 := by
  grind
