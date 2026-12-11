-- Prove2me | solution 2 for HadamardRenyiCore.hermite_quartic_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:00:52.489326+00:00
-- url     : https://prove2.me/submissions/5cbb69d1-a7f2-4aa0-bd77-b7fdc63ba16f

import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (M b u : Int) (_hM : 0 ≤ M) (hb : 0 ≤ b)
    (hu0 : 0 ≤ u) (huM : u ≤ M) :
    (u * u) * (u * u) ≤ hermiteQuad M b u := by
  have h : hermiteQuad M b u - (u * u) * (u * u) = ((u - b) * (u - b)) * ((M - u) * (M + u + 2 * b)) := by
    unfold hermiteQuad; grind
  have h1 : 0 ≤ (u - b) * (u - b) := by
    rcases Int.lt_or_le (u - b) 0 with h | h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg h h
  have h2 : 0 ≤ (M - u) * (M + u + 2 * b) := Int.mul_nonneg (by omega) (by omega)
  have h3 := Int.mul_nonneg h1 h2
  omega
