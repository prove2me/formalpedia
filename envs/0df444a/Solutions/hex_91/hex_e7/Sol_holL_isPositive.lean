-- Prove2me | solution 1 for holL_isPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:38:04.116572+00:00
-- url     : https://prove2.me/submissions/55f4d034-9e9b-4c8e-bdde-285c472010f6

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_8b.hex_43.Thm_holA_isPositive
public import Theorems.hex_d9.hex_ff.Thm_holL_eq


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable (k : ℝ)
open scoped ComplexOrder
theorem _root_.solution {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : (holL G k r).IsPositive := by
  rw [holL_eq]
  refine ContinuousLinearMap.IsPositive.smul_of_nonneg ?_ (Complex.zero_le_real.2 (by positivity))
  have := (holA_isPositive k hG hr).conj_adjoint (holH G k r * star (holR G k r))
  simpa! only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc] using this
