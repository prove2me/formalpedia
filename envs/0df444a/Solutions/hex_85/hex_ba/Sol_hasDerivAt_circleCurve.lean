-- Prove2me | solution 1 for hasDerivAt_circleCurve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:34.645188+00:00
-- url     : https://prove2.me/submissions/a4fcbee1-8ad7-444e-be31-0ef2cbbae5f2

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Complex
variable (F : ℂ → ℂ) (k : ℝ)
theorem _root_.solution {U : Set ℂ} (hU : IsOpen U) (hF : DifferentiableOn ℂ F U) {r θ : ℝ}
    (hr : (r : ℂ) * exp (θ * I) ∈ U) :
    HasDerivAt (fun t : ℝ => F (r * exp (t * I))) (dAng F r θ) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (r : ℂ) * exp (t * I)) (r * (exp (θ * I) * I)) θ := by
    have := ((hasDerivAt_id (θ : ℂ)).mul_const I).cexp.comp_ofReal (z := θ)
    simpa using this.const_mul (r : ℂ)
  have h2 := ((hF.differentiableAt (hU.mem_nhds hr)).hasDerivAt).comp θ h1
  refine (fun {f₁ f₂ d₁ d₂ x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivAt f₂ d₂ x) =>
    (by subst ef; subst ed; exact h : HasDerivAt f₁ d₁ x)) ?_ ?_ h2
  · funext t
    simp only [Function.comp_apply]
  · unfold dAng
    ring
