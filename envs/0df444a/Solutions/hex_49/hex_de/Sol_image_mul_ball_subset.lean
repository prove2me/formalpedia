-- Prove2me | solution 1 for image_mul_ball_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:42:35.673568+00:00
-- url     : https://prove2.me/submissions/5eed4fbb-9134-4d9f-bbe2-cbd0c78c664e

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric
theorem _root_.solution {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (fun z : ℂ => (s : ℂ) * z) '' ball 0 1 ⊆ ball 0 1 := by
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_ball, dist_zero_right] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
  nlinarith [norm_nonneg w]
