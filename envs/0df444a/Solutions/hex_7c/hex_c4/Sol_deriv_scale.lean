-- Prove2me | solution 1 for deriv_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:05:54.865229+00:00
-- url     : https://prove2.me/submissions/a62c2e62-ab77-41ec-9ea0-68b57b2a6c73

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (s : ℝ) (w : ℂ) :
    deriv (fun z => G ((s : ℂ) * z)) w = (s : ℂ) * deriv G ((s : ℂ) * w) := by
  have := deriv_comp_mul_left (f := G) (c := (s : ℂ)) (x := w)
  simpa [smul_eq_mul] using this
