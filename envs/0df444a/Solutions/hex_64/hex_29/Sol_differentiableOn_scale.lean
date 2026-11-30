-- Prove2me | solution 1 for differentiableOn_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:23.297873+00:00
-- url     : https://prove2.me/submissions/395fccb0-53b4-4128-a662-001697aa243b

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
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : DifferentiableOn ℂ (fun z => G ((s : ℂ) * z)) (ball 0 1) := by
  refine hG.comp (differentiableOn_id.const_mul _) fun z hz => ?_
  rw [mem_ball, dist_zero_right] at hz ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
  calc s * ‖z‖ ≤ 1 * ‖z‖ := by gcongr
    _ < 1 := by rw [one_mul]; exact hz
