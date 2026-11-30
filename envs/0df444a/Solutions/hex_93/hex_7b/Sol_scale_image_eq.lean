-- Prove2me | solution 1 for scale_image_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:05:40.805133+00:00
-- url     : https://prove2.me/submissions/d1934de2-f529-4bd1-b574-d9535bc1999d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric
theorem _root_.solution (G : ℂ → ℂ) (s : ℝ) :
    (fun z => G ((s : ℂ) * z)) '' ball 0 1 = G '' ((fun z : ℂ => (s : ℂ) * z) '' ball 0 1) := by
  rw [Set.image_image]
