-- Prove2me | solution 1 for Young.Hybrid.lgw_sum_inversion
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:50:03.212693+00:00
-- url     : https://prove2.me/submissions/a3e46116-e7ed-4434-8413-3a78d37d84c5

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Theorems.hex_ad.hex_eb.Thm_Young_Hybrid_lgw_inversion
import Theorems.hex_a8.hex_c2.Thm_Young_Hybrid_norm_gwM
import Mathlib

/-!
# The Gaussian-log weight and its Mellin inversion (Theorem 1.5, stage A3)

`w(x) = c·exp(-(log x)²)` with `c = exp((log 2)²)`, so `w ≥ 1` on `[1/2, 1]` (`one_le_lgw`).
Its Mellin transform is `w̃(s) = c√π·exp(s²/4)`, with `|w̃(σ + it)| = c√π·exp((σ² - t²)/4)`
(`norm_gwM`), and Mellin inversion holds on every vertical line (`lgw_inversion`):
`w(y) = (1/2π) ∫ w̃(σ + it) y^{-(σ + it)} dt` for `y > 0`. The proof is a Gaussian integral
(`integral_kernel_exp`) after `y = e^v`. Summing over `n` with `Σ |a_n| n^{-σ} < ∞` gives
`Σ a_n w(n/X) = (1/2π) ∫ w̃(σ + it) X^{σ + it} Σ a_n n^{-(σ + it)} dt` (`lgw_sum_inversion`).
-/

open Complex MeasureTheory

namespace Young.Hybrid

















theorem integrable_gwM_line (σ : ℝ) : Integrable fun t : ℝ ↦ gwM (σ + t * I) := by
  have hT : (0 : ℝ) < 2 * Real.sqrt Real.pi := by positivity
  have hg : Integrable fun t : ℝ ↦ Real.exp (-(1 / 4) * t ^ 2) :=
    integrable_exp_neg_mul_sq (by norm_num)
  refine (hg.const_mul (gwC * Real.sqrt Real.pi * Real.exp (σ ^ 2 / 4))).mono' ?_
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (by unfold gwM; fun_prop : Continuous fun t : ℝ ↦ gwM (σ + t * I)).aestronglyMeasurable
  · rw [norm_gwM, mul_assoc (gwC * Real.sqrt Real.pi), ← Real.exp_add]
    apply le_of_eq; congr 2; ring



theorem cpow_div_eq {x X : ℝ} (hx : 0 < x) (hX : 0 < X) (s : ℂ) :
    ((x / X : ℝ) : ℂ) ^ (-s) = (X : ℂ) ^ s * (x : ℂ) ^ (-s) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (div_pos hx hX).ne'),
    cpow_def_of_ne_zero (ofReal_ne_zero.mpr hX.ne'), cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
    ← Complex.exp_add, ← ofReal_log (div_pos hx hX).le, ← ofReal_log hX.le, ← ofReal_log hx.le,
    Real.log_div hx.ne' hX.ne']
  congr 1; push_cast; ring



end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

/-- **Mellin inversion for series**: if `Σ |a_i| m_i^{-σ} < ∞` (all `m_i > 0`) and `X > 0`, then
`Σ a_i w(m_i/X) = (1/2π) ∫ w̃(σ + it) X^{σ + it} Σ a_i m_i^{-(σ + it)} dt`. -/
theorem solution {ι : Type*} [Countable ι] (a : ι → ℂ) (m : ι → ℝ) (hm : ∀ i, 0 < m i)
    {X σ : ℝ} (hX : 0 < X) (hs : Summable fun i ↦ ‖a i‖ * m i ^ (-σ)) :
    ∑' i, a i * lgw (m i / X) = 1 / (2 * Real.pi) *
      ∫ t : ℝ, gwM (σ + t * I) * (X : ℂ) ^ (σ + t * I) *
        ∑' i, a i * (m i : ℂ) ^ (-(σ + t * I)) := by
  set F : ι → ℝ → ℂ := fun i t ↦
    gwM (σ + t * I) * (X : ℂ) ^ (σ + t * I) * (a i * (m i : ℂ) ^ (-(σ + t * I)))
  have hF : ∀ i, a i * lgw (m i / X) = 1 / (2 * Real.pi) * ∫ t, F i t := by
    intro i
    rw [lgw_inversion (div_pos (hm i) hX) σ, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul]
    congr 1; ext t
    simp only [F]
    rw [cpow_div_eq (hm i) hX]
    ring
  have hnorm : ∀ i t, ‖F i t‖ = (X ^ σ * (‖a i‖ * m i ^ (-σ))) * ‖gwM (σ + t * I)‖ := by
    intro i t
    simp only [F, norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, Complex.norm_cpow_eq_rpow_re_of_pos (hm i)]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, neg_re]
    ring
  have hG := integrable_gwM_line σ
  have hint : ∀ i, Integrable (F i) := by
    intro i
    refine (hG.norm.const_mul (X ^ σ * (‖a i‖ * m i ^ (-σ)))).mono' ?_
      (Filter.Eventually.of_forall fun t ↦ le_of_eq (hnorm i t))
    have hc : Continuous (F i) := by
      simp only [F]
      refine ((by unfold gwM; fun_prop : Continuous fun t : ℝ ↦ gwM (σ + t * I)).mul ?_).mul ?_
      · exact continuous_const.cpow (by fun_prop) fun _ ↦ Or.inl (by simpa using hX)
      · exact continuous_const.mul (continuous_const.cpow (by fun_prop)
          fun _ ↦ Or.inl (by simpa using hm i))
    exact hc.aestronglyMeasurable
  have hsum : Summable fun i ↦ ∫ t, ‖F i t‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact ((hs.mul_left (X ^ σ)).mul_right _)
  rw [tsum_congr hF, tsum_mul_left, integral_tsum_of_summable_integral_norm hint hsum]
  congr 1
  congr 1; ext t
  simp only [F]
  rw [tsum_mul_left]
