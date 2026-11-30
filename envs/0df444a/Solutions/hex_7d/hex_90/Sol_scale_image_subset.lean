-- Prove2me | solution 1 for scale_image_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:47:37.78083+00:00
-- url     : https://prove2.me/submissions/e17fdc83-9f92-4a06-bf06-22ddd622817f

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_49.hex_de.Thm_image_mul_ball_subset
public import Theorems.hex_93.hex_7b.Thm_scale_image_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric
theorem _root_.solution (G : ℂ → ℂ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (fun z => G ((s : ℂ) * z)) '' ball 0 1 ⊆ G '' ball 0 1 := by
  rw [scale_image_eq]
  exact Set.image_mono (image_mul_ball_subset hs0 hs1)
