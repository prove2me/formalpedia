-- Prove2me | solution 1 for schwartz_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:14.704252+00:00
-- url     : https://prove2.me/submissions/49f92bb8-9da2-4238-9946-63dc91a73c05

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (F : 𝓢(ℂ, ℂ)) : ∃ L, 0 ≤ L ∧ ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖ := by
  obtain ⟨C, hC0, hC⟩ := F.decay 0 1
  refine ⟨C, hC0.le, fun x y => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := F)
    (fun z _ => F.differentiableAt) (fun z _ => by
      have := hC z; rwa [pow_zero, one_mul, norm_iteratedFDeriv_one] at this)
    convex_univ (mem_univ y) (mem_univ x)
  exact this
