-- Prove2me | solution 1 for DeGiorgi.norm_sub_le_integral_fderiv_along_segment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:42:09.785846+00:00
-- url     : https://prove2.me/submissions/8c451c4f-c81c-42a5-9f75-3a19c66d0d1e

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_b7.hex_19.Def_DeGiorgi_WholeSpaceSobolev
import Definitions.hex_14.hex_4f.Def_DeGiorgi_Poincare

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set Function
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]
namespace DeGiorgi
theorem _root_.solution
    {u : E → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) (x y : E) :
    ‖u x - u y‖ ≤ ∫ t in (0 : ℝ)..‖x - y‖,
      ‖fderiv ℝ u (x + t • (‖x - y‖⁻¹ • (y - x)))‖ := by
  by_cases hxy : x = y
  · simp [hxy]
  set ω : E := ‖x - y‖⁻¹ • (y - x)
  set γ : ℝ → E := fun t => x + t • ω
  have hγ : ∀ t, HasDerivAt γ ω t := by
    intro t
    have : HasDerivAt (fun t => t • ω) ω t := by
      simpa using (hasDerivAt_id t).smul_const ω
    exact this.const_add x
  have huγ : ∀ t, HasDerivAt (u ∘ γ) ((fderiv ℝ u (γ t)) ω) t := by
    intro t
    exact (hu.differentiable (by norm_cast)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hγ t)
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ ‖x - y‖ = y := by
    simp only [γ, ω, smul_smul]
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)), one_smul]
    abel
  have hfderiv_cont : Continuous (fderiv ℝ u) := by
    have h1 : ContDiff ℝ 1 u := hu.of_le (by norm_cast)
    exact h1.continuous_fderiv (by norm_num)
  have hγ_cont : Continuous γ := by fun_prop
  have hcont_comp : Continuous (fun t => (fderiv ℝ u (γ t)) ω) :=
    (hfderiv_cont.comp hγ_cont).clm_apply continuous_const
  have hint1 : IntervalIntegrable (fun t => (fderiv ℝ u (γ t)) ω) volume 0 ‖x - y‖ :=
    hcont_comp.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => ‖fderiv ℝ u (γ t)‖) volume 0 ‖x - y‖ :=
    (continuous_norm.comp (hfderiv_cont.comp hγ_cont)).intervalIntegrable _ _
  have hftc : u y - u x = ∫ t in (0 : ℝ)..‖x - y‖, (fderiv ℝ u (γ t)) ω := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => huγ t) hint1
    simp only [Function.comp_apply, hγ0, hγ1] at this
    linarith
  have hω_norm : ‖ω‖ = 1 := by
    show ‖‖x - y‖⁻¹ • (y - x)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, norm_sub_rev y x,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))]
  rw [norm_sub_rev]
  calc ‖u y - u x‖ = ‖∫ t in (0 : ℝ)..‖x - y‖, (fderiv ℝ u (γ t)) ω‖ := by rw [hftc]
    _ ≤ ∫ t in (0 : ℝ)..‖x - y‖, ‖(fderiv ℝ u (γ t)) ω‖ :=
        intervalIntegral.norm_integral_le_integral_norm (norm_nonneg _)
    _ ≤ ∫ t in (0 : ℝ)..‖x - y‖, ‖fderiv ℝ u (γ t)‖ := by
        apply intervalIntegral.integral_mono_on (norm_nonneg _) hint1.norm hint2
        intro t ht
        calc ‖(fderiv ℝ u (γ t)) ω‖ ≤ ‖fderiv ℝ u (γ t)‖ * ‖ω‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ u (γ t)‖ := by rw [hω_norm, mul_one]
end DeGiorgi
