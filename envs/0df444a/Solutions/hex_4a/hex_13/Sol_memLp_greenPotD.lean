-- Prove2me | solution 1 for memLp_greenPotD
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:02:58.669233+00:00
-- url     : https://prove2.me/submissions/f259203c-2f58-4805-9fcf-84b8bb56c14f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict (ball (0 : ℂ) 1))) (hfm : StronglyMeasurable f) :
    MemLp (greenPotD f) 2 (volume.restrict (ball (0 : ℂ) 1)) :=
  MemLp.of_bound (stronglyMeasurable_greenPotD hfm).aestronglyMeasurable _ (by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    rw [Real.norm_eq_abs]
    exact abs_greenPotD_le hf (mem_ball_zero_iff.1 hz).le)
