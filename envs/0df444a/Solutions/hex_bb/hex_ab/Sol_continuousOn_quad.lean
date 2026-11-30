-- Prove2me | solution 1 for continuousOn_quad
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:30.557507+00:00
-- url     : https://prove2.me/submissions/646183b9-8239-4085-9f77-1844f9e5b593

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8d.hex_0f.Thm_continuousOn_holW
public import Theorems.hex_a4.hex_f1.Thm_continuous_jac


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (x : L2N) :
    ContinuousOn (fun θ => jac G r θ * ‖holW G k r θ x 0‖ ^ 2) (Icc 0 (2 * π)) := by
  refine (continuous_jac hG hr).continuousOn.mul ?_
  have h0 : ContinuousOn (fun θ => holW G k r θ x) (Icc 0 (2 * π)) :=
    (continuousOn_holW k hG hr).clm_apply continuousOn_const
  have := (coordCLM 0).continuous.comp_continuousOn h0
  have hp := (this.norm).pow 2
  refine hp.congr ?_
  intro θ hθ
  simpa only [Function.comp_apply, coordCLM_apply, Pi.pow_apply]
