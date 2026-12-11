-- Prove2me | solution 1 for WindTurbineReversalV2.quad_nonneg_convex_exterior_vertex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:11:40.04937+00:00
-- url     : https://prove2.me/submissions/6185bd25-48d3-4690-b601-b253f86acc09

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Mathlib.Tactic

open WindTurbineReversalV2

theorem solution (A B C u0 u1 v : Int)
    (hA : 0 < A) (hv1 : u0 ≤ v) (hv2 : v ≤ u1)
    (hf0 : 0 ≤ A * u0 * u0 + B * u0 + C)
    (hf1 : 0 ≤ A * u1 * u1 + B * u1 + C)
    (hext : 0 ≤ 2 * A * u0 + B ∨ 2 * A * u1 + B ≤ 0) :
    0 ≤ A * v * v + B * v + C := by
  rcases hext with h | h
  · have e : A * v * v + B * v + C = (A * u0 * u0 + B * u0 + C) + (v - u0) * (2 * A * u0 + B) + A * ((v - u0) * (v - u0)) := by ring
    have a1 : 0 ≤ (v - u0) * (2 * A * u0 + B) := mul_nonneg (by omega) h
    have a2 : 0 ≤ A * ((v - u0) * (v - u0)) := mul_nonneg hA.le (mul_self_nonneg _)
    rw [e]; linarith
  · have e : A * v * v + B * v + C = (A * u1 * u1 + B * u1 + C) + (u1 - v) * (-(2 * A * u1 + B)) + A * ((u1 - v) * (u1 - v)) := by ring
    have a1 : 0 ≤ (u1 - v) * (-(2 * A * u1 + B)) := mul_nonneg (by omega) (by omega)
    have a2 : 0 ≤ A * ((u1 - v) * (u1 - v)) := mul_nonneg hA.le (mul_self_nonneg _)
    rw [e]; linarith
