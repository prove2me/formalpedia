-- Prove2me | solution 1 for BesselWronskianParity.bump_exponent_exact_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:03:51.691229+00:00
-- url     : https://prove2.me/submissions/b01b538e-ff2a-411e-8f74-c8d8a4873576

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution (beta R : Int) :
    - (R * R * R) + beta * beta * R - 2 * beta * beta * (beta - R)
    = - ((beta - R) * (beta - R) * (2 * beta + R)) := by
  grind
