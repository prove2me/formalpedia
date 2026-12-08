-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.corrected_barrier_primitive_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:27:55.910287+00:00
-- url     : https://prove2.me/submissions/42dd9ab8-feb2-4653-8831-a4ce6d6bc0a7

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K φ : ℝ) (hφ : φ ≠ 0)
    (hD : Tendsto (fun x : ℝ => x - m*LoeffenRenaud2010.integratedScale W x +
      q*(∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z) -
      (q-φ*m)/φ^2*W x) atTop (𝓝 0))
    (hZ : Tendsto (fun x : ℝ => 1+q*LoeffenRenaud2010.integratedScale W x-(q/φ)*W x)
      atTop (𝓝 0))
    (hH : ∀ x : ℝ, 0 ≤ x →
      LoeffenRenaud2010.base W q m S K x =
        S + K*(x-m*LoeffenRenaud2010.integratedScale W x +
          q*(∫ z in (0 : ℝ)..x, LoeffenRenaud2010.integratedScale W z)) +
          S*q*LoeffenRenaud2010.integratedScale W x) :
    Tendsto (fun x : ℝ => LoeffenRenaud2010.base W q m S K x +
      ((0-(K*(0-m+q*φ⁻¹)+S*q))/φ)*W x) atTop (𝓝 0) := by
  have H := (hD.const_mul K).add (hZ.const_mul S)
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [hH x hx]
  field_simp [hφ]
  <;> ring
