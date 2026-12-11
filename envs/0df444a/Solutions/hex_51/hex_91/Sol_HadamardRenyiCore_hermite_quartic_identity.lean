-- Prove2me | solution 1 for HadamardRenyiCore.hermite_quartic_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:53:40.999664+00:00
-- url     : https://prove2.me/submissions/a3d31d8b-af90-45b4-ba87-c1fe14ee7b5a

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (M b u : Int) :
    hermiteQuad M b u - (u * u) * (u * u) =
      ((u - b) * (u - b)) * ((M - u) * (M + u + 2 * b)) := by
  unfold hermiteQuad; ring
