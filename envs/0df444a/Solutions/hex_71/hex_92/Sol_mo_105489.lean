-- Prove2me | solution 1 for mo_105489
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T13:41:15.41819+00:00
-- url     : https://prove2.me/submissions/6117de91-7a20-4a5d-a0d9-d135ad6fd5c9

import Mathlib
set_option autoImplicit false
namespace Mo105489
theorem key (w : OpenPartialHomeomorph ℂ ℂ) (z : ℂ) (hz : z ∈ w.source)
    (h1 : DifferentiableAt ℂ w z) (h2 : DifferentiableAt ℂ w.symm (w z)) :
    deriv w.symm (w z) * deriv w z = 1 := by
  have hc : HasDerivAt (w.symm ∘ w) (deriv w.symm (w z) * deriv w z) z :=
    HasDerivAt.comp z h2.hasDerivAt h1.hasDerivAt
  have hev : (w.symm ∘ w) =ᶠ[nhds z] id := by
    filter_upwards [w.open_source.mem_nhds hz] with y hy
    exact w.left_inv hy
  exact (hc.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_id z)

theorem main : ∀ (w : OpenPartialHomeomorph ℂ ℂ) (h : ℝ) (f g : ℂ → ℂ),
    (∀ z ∈ w.source, DifferentiableAt ℂ w z) →
    (∀ u ∈ w.target, DifferentiableAt ℂ w.symm u) →
    (∀ z ∈ w.source, (deriv w z).arg ≠ Real.pi) →
    ((∀ z ∈ w.source, g (w z) = (deriv w z) ^ (-(h : ℂ)) * f z) ↔
    (∀ u ∈ w.target, g u = (deriv w.symm u) ^ (h : ℂ) * f (w.symm u))) := by
  intro w h f g hd hs ha
  have eq : ∀ z ∈ w.source, deriv w.symm (w z) ^ (h : ℂ) = (deriv w z) ^ (-(h : ℂ)) := by
    intro z hz
    have hk := key w z hz (hd z hz) (hs _ (w.map_source hz))
    have hne : deriv w z ≠ 0 := right_ne_zero_of_mul_eq_one hk
    have : deriv w.symm (w z) = (deriv w z)⁻¹ := eq_inv_of_mul_eq_one_left hk
    rw [this, Complex.inv_cpow _ _ (ha z hz), Complex.cpow_neg]
  constructor
  · intro H u hu
    have hz : w.symm u ∈ w.source := w.map_target hu
    have := H _ hz
    rw [w.right_inv hu] at this
    rw [this]
    have e := eq _ hz
    rw [w.right_inv hu] at e
    rw [e]
  · intro H z hz
    have := H (w z) (w.map_source hz)
    rw [this, w.left_inv hz, eq z hz]
end Mo105489

theorem solution : ∀ (w : OpenPartialHomeomorph ℂ ℂ) (h : ℝ) (f g : ℂ → ℂ),
    (∀ z ∈ w.source, DifferentiableAt ℂ w z) →
    (∀ u ∈ w.target, DifferentiableAt ℂ w.symm u) →
    (∀ z ∈ w.source, (deriv w z).arg ≠ Real.pi) →
    ((∀ z ∈ w.source, g (w z) = (deriv w z) ^ (-(h : ℂ)) * f z) ↔
    (∀ u ∈ w.target, g u = (deriv w.symm u) ^ (h : ℂ) * f (w.symm u))) :=
  Mo105489.main
