-- Prove2me | solution 1 for hasDerivAt_polar_angle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:44:39.799755+00:00
-- url     : https://prove2.me/submissions/55df2dc5-fc99-4c0f-9dbb-405824fd3f9b

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}
theorem _root_.solution (ρ θ : ℝ) :
    HasDerivAt (fun θ : ℝ => (ρ : ℂ) * cexp (θ * I)) ((ρ : ℂ) * cexp (θ * I) * I) θ := by
  have := ((((hasDerivAt_id θ).ofReal_comp).mul_const I).cexp).const_mul (ρ : ℂ)
  simpa! only [id_eq, Complex.ofReal_one, one_mul, mul_assoc] using this
