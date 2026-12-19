-- Prove2me | solution 1 for DerivativeChainShadow.forward_half_angle_identity
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:42:19.087305+00:00
-- url     : https://prove2.me/submissions/3aa904ca-3975-403a-b741-0d7014454f65

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators
namespace SprintForwardHelpers
theorem half_angle_pair_identity (x₀ y₀ r₀ x₁ y₁ r₁ : ℝ)
    (h₀ : r₀^2=x₀^2+y₀^2) (h₁ : r₁^2=x₁^2+y₁^2)
    (hw₀ : r₀+x₀ ≠ 0) (hw₁ : r₁+x₁ ≠ 0) :
    (r₀+x₀)*(r₁+x₁)*(y₀/(r₀+x₀)-y₁/(r₁+x₁))^2 =
      2*(r₀*r₁-x₀*x₁-y₀*y₁) := by
  field_simp
  linear_combination -(r₁+x₁)^2*h₀-(r₀+x₀)^2*h₁
end SprintForwardHelpers
open SprintForwardHelpers
theorem solution {n : ℕ} (v : Fin n → ℂ)
    (hforward : ∀ i, 0 ≤ (v i).re) :
    (∑ i, ‖v i‖)^2 = (∑ i, (v i).re)^2 + (∑ i, (v i).im)^2 +
      (1 / 2 : ℝ) * ∑ i, ∑ j,
        (‖v i‖ + (v i).re) * (‖v j‖ + (v j).re) *
          ((v i).im / (‖v i‖ + (v i).re) -
            (v j).im / (‖v j‖ + (v j).re))^2 := by
  have hw (i : Fin n) (hi : v i ≠ 0) : ‖v i‖ + (v i).re ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hi) (hforward i))
  have hn (i : Fin n) : ‖v i‖^2 = (v i).re^2 + (v i).im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hp (i j : Fin n) :
      (‖v i‖ + (v i).re) * (‖v j‖ + (v j).re) *
        ((v i).im / (‖v i‖ + (v i).re) - (v j).im / (‖v j‖ + (v j).re))^2 =
        2 * (‖v i‖ * ‖v j‖ - (v i).re * (v j).re - (v i).im * (v j).im) := by
    by_cases hi : v i = 0
    · simp [hi]
    by_cases hj : v j = 0
    · simp [hj]
    exact SprintForwardHelpers.half_angle_pair_identity
      (v i).re (v i).im ‖v i‖ (v j).re (v j).im ‖v j‖
      (hn i) (hn j) (hw i hi) (hw j hj)
  simp_rw [hp]
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    pow_two]
  simp only [mul_comm]
  ring
