-- Prove2me | solution 1 for Airr_86VV0F.OV97.upper_envelope_step_defect
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:49:07.210337+00:00
-- url     : https://prove2.me/submissions/efd31ba5-f3de-4e97-8c95-924878b0c3b2

import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n m : Int) :
    n * n * numU n m * denU n (m - 2) -
    ((n * n - m * n) * denU n m * denU n (m - 2) +
     m * (m - 1) * numU n (m - 2) * denU n m) =
    2 * m * n * (6 * (n * n) - 9 * (m * n) + 3 * (m * m) - 7 * n + m) := by
  unfold denU numU
  ring
