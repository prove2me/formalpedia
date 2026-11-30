-- Prove2me | solution 1 for Kyprianou.Ch05.creepingPositiveDriftAbelianV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:21:44.054681+00:00
-- url     : https://prove2.me/submissions/379eeeed-51e5-466f-bf58-5276b999f7fa

import Mathlib
open MeasureTheory Filter Set
open scoped ENNReal Topology
set_option autoImplicit false
/-- Positive drift forces the normalised creeping Laplace limit. -/
theorem solution
    (p Phi : ℝ → ℝ) (d : ℝ) (hd : 0 < d)
    (hSlope : Tendsto (fun θ : ℝ => Phi θ / θ) atTop (nhds d))
    (hLaplace : ∀ θ : ℝ, 0 < θ →
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p x) *
        ENNReal.ofReal (Real.exp (-θ * x))).toReal = d / Phi θ) :
    Tendsto (fun θ : ℝ => θ *
      (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (p x) *
        ENNReal.ofReal (Real.exp (-θ * x))).toReal) atTop (nhds 1) := by
  have h := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => d) atTop (nhds d)).div hSlope hd.ne'
  have hlim : Tendsto (fun θ : ℝ => d / (Phi θ / θ))
      atTop (nhds 1) := by
    have hh : Tendsto ((fun _ : ℝ => d) / (fun θ : ℝ => Phi θ / θ)) atTop (nhds 1) := by simpa only [div_self hd.ne'] using h
    exact hh.congr (fun _ => rfl)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
  rw [hLaplace θ hθ, div_div_eq_mul_div]
  ring
