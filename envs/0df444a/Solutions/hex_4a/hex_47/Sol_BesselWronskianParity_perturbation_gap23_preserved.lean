-- Prove2me | solution 1 for BesselWronskianParity.perturbation_gap23_preserved
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:03:34.668806+00:00
-- url     : https://prove2.me/submissions/e666772e-5241-4510-8071-1d9d8181f7a2

import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity

theorem solution
    (B2 D23 h : Int)
    (hh_hi : 2 * h < B2 * D23) :
    B2 * D23 < 2 * (B2 * D23 - h) := by
  omega
