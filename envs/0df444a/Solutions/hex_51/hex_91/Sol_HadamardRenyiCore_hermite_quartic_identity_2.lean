-- Prove2me | solution 2 for HadamardRenyiCore.hermite_quartic_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:00:57.090435+00:00
-- url     : https://prove2.me/submissions/10cf3d8d-095b-49f1-8f48-671e91a2fe13

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (M b u : Int) :
    hermiteQuad M b u - (u * u) * (u * u) =
      ((u - b) * (u - b)) * ((M - u) * (M + u + 2 * b)) := by
  unfold hermiteQuad; grind
