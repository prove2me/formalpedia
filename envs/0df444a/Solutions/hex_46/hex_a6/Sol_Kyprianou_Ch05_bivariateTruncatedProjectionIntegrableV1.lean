-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateTruncatedProjectionIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:00:44.844039+00:00
-- url     : https://prove2.me/submissions/dab7bbcc-065f-4dc6-844b-37fe70e40c90

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Complex Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (Pi : Measure (ℝ × ℝ))
    (hs : Pi ((Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)))ᶜ = 0)
    (hi : (∫⁻ z, ENNReal.ofReal (min (1 : ℝ) (z.1+z.2)) ∂Pi) < ⊤)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun z : ℝ × ℝ => min (1 : ℝ) |a*z.1+b*z.2|) Pi := by
  let c := max 1 (max a b)
  have hc : 1 ≤ c := le_max_left _ _
  have hca : a ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcb : b ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hAE : ∀ᵐ z ∂Pi, z ∈ (Ici (0 : ℝ)) ×ˢ (Ici (0 : ℝ)) := by
    rw [ae_iff]
    exact hs
  refine ⟨by fun_prop,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hbound : (fun z : ℝ × ℝ => ENNReal.ofReal ‖min (1 : ℝ) |a*z.1+b*z.2|‖)
      ≤ᵐ[Pi] (fun z : ℝ × ℝ => ENNReal.ofReal c * ENNReal.ofReal (min 1 (z.1+z.2))) := by
    filter_upwards [hAE] with z hz
    have h1 : 0 ≤ z.1 := hz.1
    have h2 : 0 ≤ z.2 := hz.2
    have hq : 0 ≤ a*z.1+b*z.2 := add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (abs_nonneg _)),abs_of_nonneg hq,
      ← ENNReal.ofReal_mul (zero_le_one.trans hc)]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : z.1+z.2 ≤ 1
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (add_le_add (mul_le_mul_of_nonneg_right hca h1)
        (mul_le_mul_of_nonneg_right hcb h2) |>.trans_eq (by ring))
    · rw [min_eq_left (le_of_not_ge h),mul_one]
      exact (min_le_left _ _).trans hc
  apply lt_of_le_of_lt (lintegral_mono_ae hbound)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hi

