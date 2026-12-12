-- Prove2me | solution 1 for Airr_86VV0F.OV97.lower_envelope_step_defect
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:50:13.024436+00:00
-- url     : https://prove2.me/submissions/41933e4b-864a-42dd-9c0e-e53daf4d479d

import Mathlib.Tactic.Ring
import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem solution (n m : Int) :
    (n * n - m * n) * denL n m * denL n (m - 2) +
    m * (m - 1) * numL n (m - 2) * denL n m -
    n * n * numL n m * denL n (m - 2) =
    2 * m * (m - 1) * (n - m) * n := by
  unfold denL numL
  ring
