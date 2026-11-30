-- Prove2me | solution 1 for scale_image_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:56.045958+00:00
-- url     : https://prove2.me/submissions/8e7e7a69-adb2-490d-8046-6cdeb8a4cdc3

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_d0.hex_b8.Thm_image_mul_ball_mono
public import Theorems.hex_93.hex_7b.Thm_scale_image_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric
theorem _root_.solution (G : ℂ → ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (fun z => G ((a : ℂ) * z)) '' ball 0 1 ⊆ (fun z => G ((b : ℂ) * z)) '' ball 0 1 := by
  rw [scale_image_eq, scale_image_eq]
  exact Set.image_mono (image_mul_ball_mono ha hab)
