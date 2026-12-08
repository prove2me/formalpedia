-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_log_derivative_from_exit_ratio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:59:34.581963+00:00
-- url     : https://prove2.me/submissions/aa643959-f01f-4ffa-9fc0-7d496c43de76

import Theorems.hex_3c.hex_3e.Thm_LoeffenRenaud2010_Bridges_antitone_derivative_limit_from_unit_increments
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (W : ℝ → ℝ) (φ : ℝ)
    (hpos : ∀ x : ℝ, 0 < x → 0 < W x)
    (hdiff : ∀ x : ℝ, 0 < x → DifferentiableAt ℝ W x)
    (hconc : ConcaveOn ℝ (Ioi 0) (fun x => Real.log (W x)))
    (hR : Tendsto (fun x : ℝ => W x / W (x+1)) atTop (𝓝 (Real.exp (-φ)))) :
    Tendsto (fun x : ℝ => deriv W x / W x) atTop (𝓝 φ) := by
  let f (x : ℝ) := Real.log (W x)
  have hfd (x : ℝ) (hx : 0 < x) : HasDerivAt f (deriv W x / W x) x :=
    (hdiff x hx).hasDerivAt.log (hpos x hx).ne'
  have hf : Tendsto (fun x : ℝ => f (x+1)-f x) atTop (𝓝 φ) := by
    have H := ((Real.continuousAt_log (Real.exp_pos (-φ)).ne').tendsto.comp hR).neg
    rw [Real.log_exp, neg_neg] at H
    apply H.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [f, Function.comp_def]
    rw [Real.log_div (hpos x hx).ne' (hpos (x+1) (by linarith)).ne', neg_sub]
  have H := LoeffenRenaud2010.Bridges.antitone_derivative_limit_from_unit_increments f φ
    (fun x hx => (hfd x hx).differentiableAt)
    (hconc.antitoneOn_deriv (fun x hx => (hfd x hx).differentiableAt)) hf
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (hfd x hx).deriv
