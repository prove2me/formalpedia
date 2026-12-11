-- Prove2me | solution 1 for HadamardRenyiCore.hermite_quartic_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:52:44.246184+00:00
-- url     : https://prove2.me/submissions/5122309f-270c-4692-a875-39c053fbba6e

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (M b u : Int) (_hM : 0 ≤ M) (hb : 0 ≤ b)
    (hu0 : 0 ≤ u) (huM : u ≤ M) :
    (u * u) * (u * u) ≤ hermiteQuad M b u := by
  have h : hermiteQuad M b u - (u * u) * (u * u) = (M - u) * ((u - b) * (u - b)) * (M + 2 * b + u) := by
    unfold hermiteQuad; ring
  have h2 : 0 ≤ (M - u) * ((u - b) * (u - b)) * (M + 2 * b + u) :=
    mul_nonneg (mul_nonneg (by omega) (mul_self_nonneg _)) (by omega)
  linarith
