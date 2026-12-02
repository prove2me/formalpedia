-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.appendix_F_T_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:21:42.885571+00:00
-- url     : https://prove2.me/submissions/acc534c0-0f9e-40b7-86c2-9052ca6a5fe5

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open Set MeasureTheory
open SmoothAmbEq.Gaussian

namespace TAl

lemma pt (M : Model) (hα : M.α < 1) {x : ℝ} (hx : 0 < x) :
    |1 / (1 + x) ^ 2| • (1 / ψ M (x / (1 + x)))
      = Real.exp (-x) * (1 + (1 - M.α) * x) ^ (M.α / (1 - M.α)) := by
  have h1 : 0 < 1 + x := by linarith
  have hα1 : M.α - 1 ≠ 0 := by linarith
  have h2 : 0 < 1 + (1 - M.α) * x := by
    have := mul_pos (sub_pos.mpr hα) hx
    linarith
  have hα2 : 1 - M.α ≠ 0 := by linarith
  have e1 : x / (1 + x) / (1 - x / (1 + x)) = x := by field_simp; ring
  have e2 : 1 - x / (1 + x) = (1 + x)⁻¹ := by field_simp; ring
  have e3 : 1 - M.α * (x / (1 + x)) = (1 + (1 - M.α) * x) / (1 + x) := by field_simp; ring
  simp only [ψ, e2, e3]
  rw [Real.inv_rpow h1.le, Real.div_rpow h2.le h1.le, abs_of_pos (by positivity), smul_eq_mul]
  set p := (M.α - 2) / (M.α - 1) with hp
  set q := M.α / (M.α - 1) with hq
  have hpq : p + q = 2 := by rw [hp, hq]; field_simp; ring
  have hA : (1 + x) ^ p * (1 + x) ^ q = (1 + x) ^ 2 := by
    rw [← Real.rpow_add h1, hpq]; norm_num
  have hneg : (1 + (1 - M.α) * x) ^ (M.α / (1 - M.α)) = ((1 + (1 - M.α) * x) ^ q)⁻¹ := by
    rw [← Real.rpow_neg h2.le, hq]; congr 1; field_simp; ring
  rw [hneg, Real.exp_neg]
  have a1 := Real.rpow_pos_of_pos h1 p
  have a2 := Real.rpow_pos_of_pos h1 q
  have a3 := Real.rpow_pos_of_pos h2 q
  have a4 := Real.exp_pos x
  field_simp
  rw [← hA]

theorem t_alpha (M : Model) (hα : M.α < 1) :
    M.σ ^ 2 * (M.ζ M.T)⁻¹ * Ψ M 1
      = (M.T + M.σ ^ 2 / M.σ₀ ^ 2)
        * ∫ x in Ioi (0 : ℝ), Real.exp (-x) * (1 + (1 - M.α) * x) ^ (M.α / (1 - M.α)) := by
  have hσ := M.hσ; have hσ₀ := M.hσ₀
  have hconst : M.σ ^ 2 * (M.ζ M.T)⁻¹ = M.T + M.σ ^ 2 / M.σ₀ ^ 2 := by
    simp only [Model.ζ]; field_simp; ring
  rw [hconst]
  congr 1
  set f : ℝ → ℝ := fun x => x / (1 + x) with hf
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt f (1 / (1 + x) ^ 2) (Ioi 0) x := by
    intro x hx
    have h1 : (1 + x) ≠ 0 := by have : (0:ℝ) < x := hx; linarith
    have := (hasDerivAt_id x).div ((hasDerivAt_id x).const_add 1) h1
    refine this.hasDerivWithinAt.congr_deriv ?_
    simp only [id]; field_simp; ring
  have hinj : InjOn f (Ioi 0) := by
    intro x hx y hy hxy
    have h1 : (1 + x) ≠ 0 := by have : (0:ℝ) < x := hx; linarith
    have h2 : (1 + y) ≠ 0 := by have : (0:ℝ) < y := hy; linarith
    simp only [hf] at hxy
    field_simp at hxy
    linarith
  have himg : f '' Ioi 0 = Ioo 0 1 := by
    ext s; constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (0:ℝ) < x := hx
      refine ⟨by simp only [hf]; positivity, ?_⟩
      simp only [hf]; rw [div_lt_one (by linarith)]; linarith
    · rintro ⟨hs0, hs1⟩
      refine ⟨s / (1 - s), div_pos hs0 (by linarith), ?_⟩
      simp only [hf]
      have : (1 - s) ≠ 0 := by linarith
      field_simp; ring
  have hcv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun s => 1 / ψ M s)
  rw [himg] at hcv
  have hΨ : Ψ M 1 = ∫ s in Ioo (0 : ℝ) 1, 1 / ψ M s := by
    rw [Ψ, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [hΨ, hcv]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  exact pt M hα hx

end TAl

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (hα : M.α < 1) :
    M.σ ^ 2 * (M.ζ M.T)⁻¹ * Ψ M 1
      = (M.T + M.σ ^ 2 / M.σ₀ ^ 2)
        * ∫ x in Ioi (0 : ℝ), Real.exp (-x) * (1 + (1 - M.α) * x) ^ (M.α / (1 - M.α)) :=
  TAl.t_alpha M hα
