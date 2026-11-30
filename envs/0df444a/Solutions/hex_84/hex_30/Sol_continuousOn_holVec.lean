-- Prove2me | solution 1 for continuousOn_holVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:28:11.109187+00:00
-- url     : https://prove2.me/submissions/cbca77f7-e867-4641-998e-9a9f3c9c5ec5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8d.hex_0f.Thm_continuousOn_holW


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : ContinuousOn (holVec G k r) (Icc 0 (2 * π)) := by
  have hW := continuousOn_holW k hG hr
  have h1 : ContinuousOn (fun θ => star (holW G k r θ) e0) (Icc 0 (2 * π)) :=
    (continuous_star.comp_continuousOn hW).clm_apply continuousOn_const
  exact (holH G k r * star (holR G k r)).continuous.comp_continuousOn h1
