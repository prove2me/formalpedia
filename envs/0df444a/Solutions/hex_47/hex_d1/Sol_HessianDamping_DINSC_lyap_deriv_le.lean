-- Prove2me | solution 1 for HessianDamping.DINSC.lyap_deriv_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:24:31.616171+00:00
-- url     : https://prove2.me/submissions/9536aa73-38fb-42fe-b912-49145ec6360b

import Definitions.hex_66.hex_43.Def_HessianDamping_DINSC_Setting
import Theorems.hex_1a.hex_dc.Thm_HessianDamping_DINSC_lyap_deriv_ineq

set_option autoImplicit false
set_option maxHeartbeats 800000
open Set
open scoped InnerProductSpace
open HessianDamping.DINSC

private theorem strong_first_order
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (hf : Differentiable ℝ f) (μ : ℝ)
    (hsc : IsStronglyConvex f μ) (x y : H) :
    f x + inner ℝ (gradient f x) (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have hc := ConvexOn.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] H) hsc
  have hl : HasDerivAt (AffineMap.lineMap x y : ℝ → H) (y - x) 0 :=
    AffineMap.hasDerivAt_lineMap
  have hd : HasFDerivAt f (fderiv ℝ f x) (AffineMap.lineMap x y (0 : ℝ)) := by
    simpa using (hf x).hasFDerivAt
  have hpath := (hd.comp_hasDerivAt (0 : ℝ) hl).sub (hl.norm_sq.const_mul (μ / 2))
  have hs := hc.le_slope_of_hasDerivAt (x := (0 : ℝ)) (y := 1)
    (by simp) (by simp) (by norm_num) hpath
  simp only [Function.comp_apply, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one, slope_def_field, sub_zero, div_one] at hs
  rw [← inner_gradient_left] at hs
  have hi : inner ℝ x (y - x) = inner ℝ y x - ‖x‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm x y]
  rw [hi] at hs
  rw [norm_sub_sq_real]
  nlinarith


theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (f : H → ℝ) (hfconv : ConvexOn ℝ Set.univ f) (hfC2 : ContDiff ℝ 2 f)
    (μ : ℝ) (hμ : 0 < μ) (hsc : IsStronglyConvex f μ)
    (xstar : H) (hxstar : ∀ y, f xstar ≤ f y)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (2 * Real.sqrt μ))
    (x xd xdd : ℝ → H) (hx : IsSolution19 f μ β t₀ x xd xdd) :
    ∀ t ∈ Ici t₀, ∃ E' : ℝ, HasDerivWithinAt (lyap f μ β xstar x xd) E' (Ici t₀) t ∧
      E' + Real.sqrt μ / 2 * lyap f μ β xstar x xd t + Real.sqrt μ / 2 * ‖xd t‖ ^ 2 ≤ 0 := by
  have hf : Differentiable ℝ f := hfC2.differentiable (by norm_num)
  have hmin : IsLocalMin f xstar := Filter.Eventually.of_forall hxstar
  have hzero : gradient f xstar = 0 := by
    simp only [gradient, hmin.fderiv_eq_zero, map_zero]
  intro t ht
  obtain ⟨E', hE', hineq⟩ :=
    lyap_deriv_ineq f hfconv hfC2 μ hμ hsc xstar hxstar t₀ ht₀ β x xd xdd hx t ht
  refine ⟨E', hE', ?_⟩
  let r : ℝ := Real.sqrt μ
  let z : H := x t - xstar
  let v : H := xd t
  let g : H := gradient f (x t)
  let E : ℝ := lyap f μ β xstar x xd t
  have hr : 0 < r := Real.sqrt_pos.2 hμ
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hr2 : r ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ)
  have hbound := strong_first_order f hf μ hsc xstar (x t)
  rw [hzero, inner_zero_left, add_zero] at hbound
  have hElow : μ / 2 * ‖z‖ ^ 2 ≤ E := by
    dsimp only [E, z, lyap]
    nlinarith [hbound,
      sq_nonneg ‖Real.sqrt μ • (x t - xstar) + xd t + β • gradient f (x t)‖]
  have hb2 : β * (2 * r) ≤ 1 :=
    (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hr)).mp hβ
  have hcoef : 0 ≤ β / r - (3 / 2 : ℝ) * β ^ 2 := by
    have hb3 := mul_le_mul_of_nonneg_left hb2 hβ0
    have hratio : 2 * β ^ 2 ≤ β / r :=
      (le_div_iff₀ hr).2 (by nlinarith [hb3])
    nlinarith [hratio, sq_nonneg β]
  have hyoung0 := sq_nonneg ‖r • z - (2 * β) • g‖
  simp only [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right] at hyoung0
  rw [hr2] at hyoung0
  have hyoung : β * r * inner ℝ z g ≤ μ / 4 * ‖z‖ ^ 2 + β ^ 2 * ‖g‖ ^ 2 := by
    nlinarith [hyoung0]
  have hcoefmul := mul_nonneg hcoef (sq_nonneg ‖g‖)
  have hdrop : 0 ≤ E / 2 + (β / r - β ^ 2 / 2) * ‖g‖ ^ 2 -
      β * r * inner ℝ z g := by
    nlinarith [hElow, hyoung, hcoefmul]
  have hdropmul := mul_nonneg (le_of_lt hr) hdrop
  change E' + r * (E + 1 / 2 * ‖v‖ ^ 2 +
    (β / r - β ^ 2 / 2) * ‖g‖ ^ 2 - β * r * inner ℝ z g) ≤ 0 at hineq
  change E' + r / 2 * E + r / 2 * ‖v‖ ^ 2 ≤ 0
  nlinarith [hineq, hdropmul]
