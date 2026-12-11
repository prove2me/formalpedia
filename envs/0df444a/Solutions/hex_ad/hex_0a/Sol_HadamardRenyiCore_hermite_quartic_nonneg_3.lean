-- Prove2me | solution 3 for HadamardRenyiCore.hermite_quartic_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:06:58.334464+00:00
-- url     : https://prove2.me/submissions/1e59cb28-d6e9-43fb-8b6d-058a3428c157

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (M b u : Int) (_hM : 0 ≤ M) (hb : 0 ≤ b)
    (hu0 : 0 ≤ u) (huM : u ≤ M) :
    (u * u) * (u * u) ≤ hermiteQuad M b u := by
  have h : hermiteQuad M b u - (u * u) * (u * u) =
      ((u - b) * (u - b)) * ((M - u) * (M + u + 2 * b)) := by unfold hermiteQuad; ring
  have : 0 ≤ ((u - b) * (u - b)) * ((M - u) * (M + u + 2 * b)) :=
    mul_nonneg (mul_self_nonneg _) (mul_nonneg (by linarith) (by nlinarith))
  linarith
