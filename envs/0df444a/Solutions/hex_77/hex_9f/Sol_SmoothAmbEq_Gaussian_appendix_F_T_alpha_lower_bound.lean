-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.appendix_F_T_alpha_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:24:06.389139+00:00
-- url     : https://prove2.me/submissions/8840e490-9b01-4802-9559-c8beb1e5f4da

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate
import Theorems.hex_48.hex_b8.Thm_SmoothAmbEq_Gaussian_appendix_F_T_alpha

open Set MeasureTheory
open SmoothAmbEq.Gaussian

namespace TAlLow

theorem lower (M : Model) (hα0 : 0 < M.α) (hα1 : M.α < 1) :
    M.T + M.σ ^ 2 / M.σ₀ ^ 2 ≤ M.σ ^ 2 * (M.ζ M.T)⁻¹ * Ψ M 1 := by
  rw [appendix_F_T_alpha M hα1]
  have hσ := M.hσ; have hσ₀ := M.hσ₀; have hT := M.hT
  have hc : 0 < 1 - M.α := by linarith
  set p := M.α / (1 - M.α) with hp
  have hp0 : 0 ≤ p := by positivity
  set g := fun x : ℝ => Real.exp (-x) * (1 + (1 - M.α) * x) ^ p with hg
  -- integrability of g via g ≤ e^{-(1-α)x}
  have hbound : ∀ x ∈ Ioi (0 : ℝ), ‖g x‖ ≤ Real.exp (-(1 - M.α) * x) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hb : 0 < 1 + (1 - M.α) * x := by have := mul_pos hc hx0; linarith
    have h1 : (1 + (1 - M.α) * x) ^ p ≤ Real.exp ((1 - M.α) * x) ^ p := by
      apply Real.rpow_le_rpow hb.le _ hp0
      linarith [Real.add_one_le_exp ((1 - M.α) * x)]
    rw [← Real.exp_mul] at h1
    have h2 : (1 - M.α) * x * p = M.α * x := by rw [hp]; field_simp
    rw [h2] at h1
    have hpos : 0 ≤ g x := by simp only [hg]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    calc g x ≤ Real.exp (-x) * Real.exp (M.α * x) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-(1 - M.α) * x) := by rw [← Real.exp_add]; ring_nf
  have hgc : ContinuousOn g (Ioi 0) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hb : 0 < 1 + (1 - M.α) * x := by have := mul_pos hc hx0; linarith
    apply ContinuousAt.continuousWithinAt
    exact (Real.continuous_exp.comp continuous_neg).continuousAt.mul
      ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).rpow_const
        (Or.inl hb.ne'))
  have hgi : IntegrableOn g (Ioi 0) :=
    Integrable.mono' (exp_neg_integrableOn_Ioi 0 hc) (hgc.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall hbound))
  have hmono : ∫ x in Ioi (0 : ℝ), Real.exp (-x) ≤ ∫ x in Ioi (0 : ℝ), g x := by
    apply setIntegral_mono_on (integrableOn_exp_neg_Ioi 0) hgi measurableSet_Ioi
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have hb : 1 ≤ 1 + (1 - M.α) * x := by have := mul_pos hc hx0; linarith
    have := Real.one_le_rpow hb hp0
    simp only [hg]
    nlinarith [Real.exp_pos (-x)]
  rw [integral_exp_neg_Ioi_zero] at hmono
  have hK : 0 < M.T + M.σ ^ 2 / M.σ₀ ^ 2 := by positivity
  nlinarith

end TAlLow

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (hα0 : 0 < M.α) (hα1 : M.α < 1) :
    M.T + M.σ ^ 2 / M.σ₀ ^ 2 ≤ M.σ ^ 2 * (M.ζ M.T)⁻¹ * Ψ M 1 :=
  TAlLow.lower M hα0 hα1
