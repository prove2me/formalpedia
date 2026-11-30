-- Prove2me | solution 1 for coefAng_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:20.558842+00:00
-- url     : https://prove2.me/submissions/f62a95d9-ce33-4ab7-8be0-26aae451dd1d

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_15.hex_37.Thm_dAng_scale

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (s r : ℝ) :
    coefAng (fun z => G ((s : ℂ) * z)) k r = coefAng G k (s * r) := by
  funext θ
  simp only [coefAng, dAng_scale]
