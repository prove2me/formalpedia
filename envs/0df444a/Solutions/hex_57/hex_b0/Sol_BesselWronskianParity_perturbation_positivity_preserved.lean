-- Prove2me | solution 1 for BesselWronskianParity.perturbation_positivity_preserved
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:03:05.976983+00:00
-- url     : https://prove2.me/submissions/99e5b699-8bdb-4c03-94a0-0ddf108ee103

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution
    (A1 A2 h rho : Int)
    (hrho1 : 4 * rho ≤ A1) (hrho2 : 2 * rho ≤ A2)
    (hh_lo : -rho < h) :
    A1 < 2 * (A1 + 2 * h) ∧ A2 < 2 * (A2 + h) := by
  omega
