-- Prove2me | solution 1 for continuous_polar_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:21.125472+00:00
-- url     : https://prove2.me/submissions/3304b594-27e0-4406-94b7-5e29d1a613c3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_a0.hex_98.Thm_polar_mem_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {v : ℂ → ℂ} {R ρ : ℝ} (hv : ContinuousOn v (ball 0 R))
    (hρ : |ρ| < R) : Continuous fun θ : ℝ => v (ρ * cexp (θ * I)) :=
  hv.comp_continuous (by fun_prop) fun θ => polar_mem_ball θ hρ
