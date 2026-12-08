-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_coefficient_limit_from_scale_ratios
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:00:10.570474+00:00
-- url     : https://prove2.me/submissions/fc3241a4-2c7d-460f-b7d0-43a81e1cce9b

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (q m S K φ : ℝ) (hφ : 0 < φ)
    (hW : Tendsto W atTop atTop)
    (hD : Tendsto (fun x => deriv W x / W x) atTop (𝓝 φ))
    (hI : Tendsto (fun x => LoeffenRenaud2010.integratedScale W x / W x)
      atTop (𝓝 φ⁻¹)) :
    Tendsto (LoeffenRenaud2010.F W q m S K) atTop
      (𝓝 ((0 - (K*(0-m+q*φ⁻¹) + S*q))/φ)) := by
  let I := LoeffenRenaud2010.integratedScale W
  have hw : Tendsto (fun x => (W x)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hW
  have hC := ((hw.sub (tendsto_const_nhds (x:=m))).add (hI.const_mul q)).const_mul K
  have hN := hw.sub (hC.add (tendsto_const_nhds (x:=S*q)))
  have hQ := hN.div hD hφ.ne'
  apply hQ.congr'
  have H : ∀ᶠ x in atTop, 0 < W x := hW.eventually_gt_atTop 0
  filter_upwards [H,eventually_gt_atTop (0 : ℝ)] with x hwx hx
  have he : deriv W x / W x = 0 ↔ deriv W x = 0 := by simp [hwx.ne']
  simp [LoeffenRenaud2010.F,LoeffenRenaud2010.A,scaleDeriv,divE,hx.ne',I]
  by_cases hh : deriv W x = 0
  · simp [hh]
  · field_simp [hwx.ne',hh]
    <;> ring
