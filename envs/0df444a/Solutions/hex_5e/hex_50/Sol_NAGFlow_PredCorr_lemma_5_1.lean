-- Prove2me | solution 1 for NAGFlow.PredCorr.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:29.356727+00:00
-- url     : https://prove2.me/submissions/73d89d9f-2e3d-41b3-b3a7-8b6f0bf7fcda

import Mathlib
import Definitions.hex_c9.hex_c4.Def_NAGFlow_PredCorr_Setting

open NAGFlow.PredCorr

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ : ℝ) (hf : IsS1 f gradf μ)
    (xstar : V) (hxstar : ∀ y, f xstar ≤ f y)
    (αk γk γk1 : ℝ) (hα : 0 < αk) (hγ : 0 < γk)
    (hγk1 : (γk1 - γk) / αk = μ - γk1)
    (xk vk xk1 vk1 : V) (hstep : IsGSStep gradf μ αk γk xk vk xk1 vk1) :
    lyapPt f xstar xk1 vk1 γk1 - lyapPt f xstar xk vk γk ≤
        -αk * lyapPt f xstar xk1 vk1 γk1 - γk / 2 * ‖vk1 - vk‖ ^ 2
          - αk * inner ℝ (gradf xk1) (vk1 - vk) ∧
      lyapPt f xstar xk1 vk1 γk1 - lyapPt f xstar xk vk γk ≤
        -αk * lyapPt f xstar xk1 vk1 γk1 + αk ^ 2 / (2 * γk) * ‖gradf xk1‖ ^ 2 := by
  -- Apply the supporting inequalities at the new point, with weights 1 and αk.
  have hfun : f xk1 - f xk + αk * (f xk1 - f xstar) ≤
      αk * inner ℝ (gradf xk1) (vk - xstar) - αk * (μ / 2 * ‖xstar - xk1‖ ^ 2) := by
    have hμ : 0 ≤ μ / 2 := div_nonneg hf.mu_nonneg (by norm_num)
    have h₁ := (mul_nonneg hμ (sq_nonneg ‖xk - xk1‖)).trans (hf.mu_convex xk xk1)
    have h₂ := hf.mu_convex xstar xk1
    have hx : 1 / αk * inner ℝ (gradf xk1) (xk1 - xk) =
        inner ℝ (gradf xk1) (vk - xk1) := by
      rw [← real_inner_smul_right, hstep.x_eq]
    field_simp at hx
    simp only [inner_sub_right] at h₁ h₂ hx ⊢
    linear_combination h₁ + αk * h₂ + hx
  -- Pair the velocity update with vk1 - xstar and polarize both differences.
  have hkin : γk1 / 2 * ‖vk1 - xstar‖ ^ 2 - γk / 2 * ‖vk - xstar‖ ^ 2 +
      αk * (γk1 / 2 * ‖vk1 - xstar‖ ^ 2) ≤
      αk * (μ / 2 * ‖xstar - xk1‖ ^ 2) - γk / 2 * ‖vk1 - vk‖ ^ 2 -
        αk * inner ℝ (gradf xk1) (vk1 - xstar) := by
    have hv : 1 / αk * inner ℝ (vk1 - vk) (vk1 - xstar) =
        μ / γk * inner ℝ (xk1 - vk1) (vk1 - xstar) -
        1 / γk * inner ℝ (gradf xk1) (vk1 - xstar) := by
      rw [← real_inner_smul_left, hstep.v_eq, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left]
    field_simp at hv
    have hpar := (div_eq_iff hα.ne').mp hγk1
    have hvel := norm_sub_sq_real (vk1 - vk) (vk1 - xstar)
    rw [sub_sub_sub_cancel_left, norm_sub_rev xstar vk] at hvel
    have hpos := norm_add_sq_real (xk1 - vk1) (vk1 - xstar)
    rw [sub_add_sub_cancel, norm_sub_rev xk1 xstar] at hpos
    have hrem := mul_nonneg hf.mu_nonneg (sq_nonneg ‖xk1 - vk1‖)
    linear_combination ‖vk1 - xstar‖ ^ 2 / 2 * hpar - γk / 2 * hvel + hv -
      αk * μ / 2 * hpos + αk / 2 * hrem
  have h81 : lyapPt f xstar xk1 vk1 γk1 - lyapPt f xstar xk vk γk ≤
      -αk * lyapPt f xstar xk1 vk1 γk1 - γk / 2 * ‖vk1 - vk‖ ^ 2 -
        αk * inner ℝ (gradf xk1) (vk1 - vk) := by
    unfold lyapPt
    simp only [inner_sub_right] at hfun hkin ⊢
    linear_combination hfun + hkin
  refine ⟨h81, h81.trans ?_⟩
  -- Complete the square in the velocity increment.
  have hsq := sq_nonneg ‖αk • gradf xk1 + γk • (vk1 - vk)‖
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs] at hsq
  field_simp
  linarith only [hsq]
