-- Prove2me | solution 1 for continuousOn_coefAng_uncurry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:14:22.28421+00:00
-- url     : https://prove2.me/submissions/2cab4933-4929-4665-960a-6705ba5bf6eb

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_dc.hex_ce.Thm_continuousOn_dAng_uncurry

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb : b < 1) :
    ContinuousOn (Function.uncurry (coefAng G k)) (Icc 0 b ×ˢ univ) := by
  have hd := continuousOn_dAng_uncurry hG hb
  have h1 : ContinuousOn (fun p : ℝ × ℝ => ((dAng G p.1 p.2).re : ℂ)) (Icc 0 b ×ˢ univ) :=
    continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn hd)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => ((dAng G p.1 p.2).im : ℂ)) (Icc 0 b ×ˢ univ) :=
    continuous_ofReal.comp_continuousOn (continuous_im.comp_continuousOn hd)
  exact (h1.smul continuousOn_const).add (h2.smul continuousOn_const)
