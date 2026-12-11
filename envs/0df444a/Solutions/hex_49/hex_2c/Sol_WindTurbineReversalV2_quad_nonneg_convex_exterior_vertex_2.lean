-- Prove2me | solution 2 for WindTurbineReversalV2.quad_nonneg_convex_exterior_vertex
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:24:42.722684+00:00
-- url     : https://prove2.me/submissions/2fe42874-7961-42a4-8f07-9d6d9bd6e448

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (A B C u0 u1 v : Int)
    (hA : 0 < A) (hv1 : u0 ≤ v) (hv2 : v ≤ u1)
    (hf0 : 0 ≤ A * u0 * u0 + B * u0 + C)
    (hf1 : 0 ≤ A * u1 * u1 + B * u1 + C)
    (hext : 0 ≤ 2 * A * u0 + B ∨ 2 * A * u1 + B ≤ 0) :
    0 ≤ A * v * v + B * v + C := by
  rcases hext with hleft | hright
  · have ht1 : 0 ≤ A * (v - u0) := Int.mul_nonneg (by omega) (by omega)
    have ht2 : 0 ≤ (v - u0) * (A * (v - u0) + (2 * A * u0 + B)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hid : (A * v * v + B * v + C) - (A * u0 * u0 + B * u0 + C) =
        (v - u0) * (A * (v - u0) + (2 * A * u0 + B)) := by grind
    omega
  · have ht1 : 0 ≤ A * (u1 - v) := Int.mul_nonneg (by omega) (by omega)
    have ht2 : 0 ≤ (u1 - v) * (A * (u1 - v) - (2 * A * u1 + B)) :=
      Int.mul_nonneg (by omega) (by omega)
    have hid : (A * v * v + B * v + C) - (A * u1 * u1 + B * u1 + C) =
        (u1 - v) * (A * (u1 - v) - (2 * A * u1 + B)) := by grind
    omega
