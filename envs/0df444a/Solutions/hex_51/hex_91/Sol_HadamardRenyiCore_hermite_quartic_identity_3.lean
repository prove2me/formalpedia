-- Prove2me | solution 3 for HadamardRenyiCore.hermite_quartic_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:06:57.338548+00:00
-- url     : https://prove2.me/submissions/969b4dd6-c209-4f4b-80f0-8685d55c328c

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (M b u : Int) :
    hermiteQuad M b u - (u * u) * (u * u) =
      ((u - b) * (u - b)) * ((M - u) * (M + u + 2 * b)) := by
  unfold hermiteQuad; ring
