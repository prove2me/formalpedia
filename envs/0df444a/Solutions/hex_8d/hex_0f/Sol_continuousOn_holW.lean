-- Prove2me | solution 1 for continuousOn_holW
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:41.541408+00:00
-- url     : https://prove2.me/submissions/b4bc3f1b-3f4c-44e2-a236-e60b9b342d86

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_9e.hex_e4.Thm_holW_spec
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : ContinuousOn (holW G k r) (Icc 0 (2 * π)) := fun θ hθ =>
  ((holW_spec k isOpen_ball hG (circ_mem_ball hr)).2 θ hθ).continuousWithinAt
