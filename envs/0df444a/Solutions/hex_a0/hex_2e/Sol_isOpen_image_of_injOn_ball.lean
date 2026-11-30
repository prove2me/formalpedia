-- Prove2me | solution 1 for isOpen_image_of_injOn_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:41:42.563878+00:00
-- url     : https://prove2.me/submissions/8871f548-1d18-4ffa-a366-25bb3a0c0d3d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric
theorem _root_.solution {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hinj : Set.InjOn G (ball 0 1)) {s : Set ℂ} (hs : s ⊆ ball 0 1) (hso : IsOpen s) :
    IsOpen (G '' s) := by
  have han : AnalyticOnNhd ℂ G (ball 0 1) := hG.analyticOnNhd isOpen_ball
  rcases han.is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected with ⟨w, hw⟩ | h
  · exfalso
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have h1 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]; norm_num
    have := hinj h0 h1 ((hw 0 h0).trans (hw _ h1).symm)
    norm_num at this
  · exact h s hs hso
