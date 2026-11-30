-- Prove2me | solution 1 for continuousOn_jac_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:12:37.033846+00:00
-- url     : https://prove2.me/submissions/fb69e4ae-043b-4fd9-9471-03b94b0c5dc6

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_41.hex_1b.Thm_continuousOn_derivG_circ

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb : b < 1) :
    ContinuousOn (Function.uncurry (jac G)) (Icc 0 b ×ˢ univ) := by
  unfold jac
  exact continuous_fst.continuousOn.mul ((continuousOn_derivG_circ hG hb).norm.pow 2)
