-- Prove2me | solution 2 for mo_105489
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-18T13:55:34.330872+00:00
-- url     : https://prove2.me/submissions/52f288a3-a58f-4599-8c4f-ee5177766b35

import Mathlib

/-! # Definitions of primary fields
Source: https://mathoverflow.net/questions/105489

The passive law for a local coordinate change equals the active law for its inverse. The argument condition permits principal powers; it holds for Jacobians near 1, as in infinitesimal coordinate changes. Comparing the two laws requires reversing the coordinate change, rather than using the same map in both conventions.
-/
/-!
The chain rule identifies the derivative of the inverse coordinate change
with the reciprocal derivative. The argument hypothesis then allows the
principal logarithm to convert this reciprocal into a negative exponent.
-/

section

private lemma mo105489_power_of_inverse {a b : ℂ}
    (hab : b * a = 1) (ha : a.arg ≠ Real.pi) (s : ℂ) :
    a ^ (-s) = b ^ s := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, mul_zero] at hab
    exact zero_ne_one hab
  have hb : b = a⁻¹ := by
    calc
      b = b * a * a⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ ha0, mul_one]
      _ = a⁻¹ := by rw [hab, one_mul]
  have hlog : Complex.log (a⁻¹) = -Complex.log a := by
    apply Complex.log_inv
    exact ha
  rw [hb, Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero (inv_ne_zero ha0), hlog, mul_neg, neg_mul]

private lemma mo105489_inverse_deriv_mul
    (w : OpenPartialHomeomorph ℂ ℂ)
    (hw : ∀ z ∈ w.source, DifferentiableAt ℂ w z)
    (hi : ∀ u ∈ w.target, DifferentiableAt ℂ w.symm u)
    (z : ℂ) (hz : z ∈ w.source) :
    deriv w.symm (w z) * deriv w z = 1 := by
  have hcomp : HasDerivAt (w.symm ∘ w)
      (deriv w.symm (w z) * deriv w z) z :=
    (hi (w z) (w.map_source hz)).hasDerivAt.comp z
      (hw z hz).hasDerivAt
  have hid : HasDerivAt (id : ℂ → ℂ)
      (deriv w.symm (w z) * deriv w z) z := by
    apply hcomp.congr_of_eventuallyEq
    filter_upwards [w.open_source.mem_nhds hz] with t ht
    simp only [Function.comp_apply, id_eq, w.left_inv ht]
  exact hid.unique (hasDerivAt_id z)

end

theorem solution : ∀ (w : OpenPartialHomeomorph ℂ ℂ) (h : ℝ) (f g : ℂ → ℂ),
    (∀ z ∈ w.source, DifferentiableAt ℂ w z) →
    (∀ u ∈ w.target, DifferentiableAt ℂ w.symm u) →
    (∀ z ∈ w.source, (deriv w z).arg ≠ Real.pi) →
    ((∀ z ∈ w.source, g (w z) = (deriv w z) ^ (-(h : ℂ)) * f z) ↔
    (∀ u ∈ w.target, g u = (deriv w.symm u) ^ (h : ℂ) * f (w.symm u))) := by
  intro w h f g hw hi harg
  have hpow (z : ℂ) (hz : z ∈ w.source) :
      (deriv w z) ^ (-(h : ℂ)) =
        (deriv w.symm (w z)) ^ (h : ℂ) :=
    mo105489_power_of_inverse
      (mo105489_inverse_deriv_mul w hw hi z hz) (harg z hz) (h : ℂ)
  constructor
  · intro H u hu
    have hz : w.symm u ∈ w.source := w.map_target hu
    have heq := H (w.symm u) hz
    rw [hpow (w.symm u) hz, w.right_inv hu] at heq
    exact heq
  · intro H z hz
    have heq := H (w z) (w.map_source hz)
    rw [w.left_inv hz] at heq
    rw [hpow z hz]
    exact heq
