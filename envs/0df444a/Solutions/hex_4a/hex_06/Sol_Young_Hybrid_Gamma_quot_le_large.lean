-- Prove2me | solution 1 for Young.Hybrid.Gamma_quot_le_large
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:10:12.218102+00:00
-- url     : https://prove2.me/submissions/61eee6f8-a758-4693-9e9c-ddf44d61eec6

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_c3.hex_6b.Thm_Young_Hybrid_norm_Gamma_le_half
import Mathlib

/-!
# The gamma factor `γ_s(r)` for `Re s ≥ 1/2` (Theorem 1.5, stage E)

`norm_gammaFac_le_large`: for `1/2 ≤ σ ≤ A`,
`|γ_{σ+iy}(r)| ≤ C ((1 + |y|)(1 + |r|))^{2σ - 1}`.

The numerator `Γ(σ/2 + ib)` is compared with `Γ(1/2 + ib)` by `norm_Gamma_ratio_bounds`. The
denominator `Γ((1-σ)/2 + ib)` may have negative real part, so it is inverted by the reflection
formula, `1/|Γ(z)| = |Γ(1-z)| |sin πz| / π ≤ |Γ(1-z)| cosh(πb) / π`, and `|Γ(1/2 + ib)|² =
π / cosh(πb)` cancels the hyperbolic cosine.
-/

open Complex

namespace Young.Hybrid

theorem norm_sin_le_cosh (x y : ℝ) : ‖Complex.sin (x + y * I)‖ ≤ Real.cosh y := by
  have e : Complex.sin (x + y * I) =
      ((Real.sin x * Real.cosh y : ℝ) : ℂ) + ((Real.cos x * Real.sinh y : ℝ) : ℂ) * I := by
    rw [Complex.sin_add_mul_I]; push_cast; ring
  rw [e, Complex.norm_add_mul_I]
  have hc : 0 ≤ Real.cosh y := (Real.cosh_pos y).le
  rw [Real.sqrt_le_left hc]
  have h1 := Real.sin_sq_add_cos_sq x
  have h2 := Real.cosh_sq y
  have : (Real.sin x * Real.cosh y) ^ 2 + (Real.cos x * Real.sinh y) ^ 2 =
      Real.cosh y ^ 2 - Real.cos x ^ 2 := by
    rw [mul_pow, mul_pow, h2]; nlinarith
  nlinarith [sq_nonneg (Real.cos x)]

theorem norm_Gamma_half_sq (b : ℝ) :
    ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + b * I)‖ ^ 2 = Real.pi / Real.cosh (Real.pi * b) := by
  have h := Complex.Gamma_mul_Gamma_one_sub (((1 / 2 : ℝ) : ℂ) + b * I)
  have e1 : 1 - (((1 / 2 : ℝ) : ℂ) + b * I) = (starRingEnd ℂ) (((1 / 2 : ℝ) : ℂ) + b * I) := by
    apply Complex.ext <;> simp; norm_num
  have e2 : Complex.sin (Real.pi * (((1 / 2 : ℝ) : ℂ) + b * I)) = Real.cosh (Real.pi * b) := by
    have : (Real.pi : ℂ) * (((1 / 2 : ℝ) : ℂ) + b * I) = Real.pi / 2 + ((Real.pi * b : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [this, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.cos_mul_I]
    push_cast; ring
  rw [e1, Complex.Gamma_conj, Complex.mul_conj, e2] at h
  have h' : ((‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + b * I)‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi / Real.cosh (Real.pi * b) : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, h, ofReal_div]
  exact_mod_cast h'







end Young.Hybrid



open Complex
open Young
open Young.Hybrid

/-- For `1/2 ≤ σ ≤ A`: `|Γ(σ/2 + ib)| / |Γ((1-σ)/2 + ib)| ≤ C (1 + |b|)^{σ - 1/2}`. -/
theorem solution {A : ℝ} (hA : 1 / 2 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ b : ℝ, 1 / 2 ≤ σ → σ ≤ A →
      ‖Complex.Gamma ((σ / 2 : ℝ) + b * I)‖ / ‖Complex.Gamma (((1 - σ) / 2 : ℝ) + b * I)‖ ≤
        C * (1 + |b|) ^ (σ - 1 / 2) := by
  obtain ⟨C, hC, hCb⟩ := norm_Gamma_le_half (B := (1 + A) / 2) (by linarith)
  refine ⟨C ^ 2, by positivity, fun σ b h1 h2 ↦ ?_⟩
  set z : ℂ := (((1 - σ) / 2 : ℝ) : ℂ) + b * I with hz
  by_cases hΓ : Complex.Gamma z = 0
  · rw [hΓ, norm_zero, div_zero]; positivity
  have hw : (1 - z) = (starRingEnd ℂ) ((((1 + σ) / 2 : ℝ) : ℂ) + b * I) := by
    apply Complex.ext
    · simp only [hz, sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_zero, Complex.conj_re]; ring
    · simp only [hz, sub_im, one_im, add_im, ofReal_re, mul_im, I_re, mul_zero, ofReal_im, I_im,
        mul_one, Complex.conj_im, zero_add, zero_sub, add_zero]
  have hre : 0 < (1 - z).re := by simp [hz]; linarith
  have hΓ' : Complex.Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h; rw [h, div_zero] at hrefl; exact mul_ne_zero hΓ hΓ' hrefl
  have hnorm : ‖Complex.Gamma z‖ * ‖Complex.Gamma (1 - z)‖ =
      Real.pi / ‖Complex.sin (Real.pi * z)‖ := by
    rw [← norm_mul, hrefl, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hsinle : ‖Complex.sin (Real.pi * z)‖ ≤ Real.cosh (Real.pi * b) := by
    have : (Real.pi : ℂ) * z = ((Real.pi * ((1 - σ) / 2) : ℝ) : ℂ) + ((Real.pi * b : ℝ) : ℂ) * I := by
      rw [hz]; push_cast; ring
    rw [this]; exact norm_sin_le_cosh _ _
  have hGz : 0 < ‖Complex.Gamma z‖ := norm_pos_iff.2 hΓ
  have hinv : 1 / ‖Complex.Gamma z‖ ≤
      ‖Complex.Gamma ((((1 + σ) / 2 : ℝ) : ℂ) + b * I)‖ * Real.cosh (Real.pi * b) / Real.pi := by
    rw [hw, Complex.Gamma_conj, Complex.norm_conj] at hnorm
    have hsp : 0 < ‖Complex.sin (Real.pi * z)‖ := norm_pos_iff.2 hsin
    rw [div_le_div_iff₀ hGz Real.pi_pos, one_mul]
    have : Real.pi = ‖Complex.Gamma z‖ * ‖Complex.Gamma ((((1 + σ) / 2 : ℝ) : ℂ) + b * I)‖ *
        ‖Complex.sin (Real.pi * z)‖ := by
      rw [hnorm]; field_simp
    calc Real.pi = _ := this
      _ ≤ ‖Complex.Gamma z‖ * ‖Complex.Gamma ((((1 + σ) / 2 : ℝ) : ℂ) + b * I)‖ *
          Real.cosh (Real.pi * b) := by gcongr
      _ = _ := by ring
  have hn := hCb (σ / 2) b (by linarith) (by linarith)
  have hd := hCb ((1 + σ) / 2) b (by linarith) (by linarith)
  have hhalf := norm_Gamma_half_sq b
  set g2 := ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + b * I)‖
  have hcosh : 0 < Real.cosh (Real.pi * b) := Real.cosh_pos _
  have hb1 : 0 < 1 + |b| := by positivity
  rw [div_eq_mul_one_div]
  calc ‖Complex.Gamma ((σ / 2 : ℝ) + b * I)‖ * (1 / ‖Complex.Gamma z‖)
      ≤ (C * g2 * (1 + |b|) ^ (σ / 2 - 1 / 2)) *
        ((C * g2 * (1 + |b|) ^ ((1 + σ) / 2 - 1 / 2)) * Real.cosh (Real.pi * b) / Real.pi) := by
        exact mul_le_mul hn (hinv.trans (by gcongr)) (by positivity) (by positivity)
    _ = C ^ 2 * (g2 ^ 2 * Real.cosh (Real.pi * b) / Real.pi) *
        ((1 + |b|) ^ (σ / 2 - 1 / 2) * (1 + |b|) ^ ((1 + σ) / 2 - 1 / 2)) := by ring
    _ = C ^ 2 * (1 + |b|) ^ (σ - 1 / 2) := by
        rw [hhalf, ← Real.rpow_add hb1]
        field_simp
        ring_nf
