-- Prove2me | solution 1 for integrableOn_ball_inv_norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:07:53.470469+00:00
-- url     : https://prove2.me/submissions/8da47e75-ed66-4d29-8ecf-b0ce5bf27b2c

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (R : ℝ) :
    IntegrableOn (fun y : ℂ => ‖y‖⁻¹) (ball 0 R) :=
  integrableOn_ball_radial (g := fun t => t⁻¹) measurable_inv (C := 1) fun t ht => by
    rw [mul_inv_cancel₀ ht.1.ne']; simp
