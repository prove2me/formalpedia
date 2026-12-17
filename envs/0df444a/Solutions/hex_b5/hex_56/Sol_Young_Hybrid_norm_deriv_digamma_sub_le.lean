-- Prove2me | solution 1 for Young.Hybrid.norm_deriv_digamma_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:00:44.531785+00:00
-- url     : https://prove2.me/submissions/e5dde033-e42d-4303-9906-78df2be40308

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_36.hex_f2.Thm_Young_Hybrid_ne_zero_of_re_pos
import Theorems.hex_b2.hex_14.Thm_Young_Hybrid_norm_deriv_digamma_sub_inv_le
import Mathlib

/-!
# Derivatives of the gamma factor `γ_s(r)` (Theorem 1.5, stage A1)

For `0 < σ₀ ≤ σ ≤ 1/2` and all real `y`, `r` (with `s = σ + iy`):
`|∂_r^j γ_s(r)| ≤ C (1 + |y|)^5 (1 + |r|)^{2σ - 1 - j}` for `j ≤ 2`.

The proof writes `γ' = γ L` with `L = (i/2)(ψ(a₊) - ψ(b₊) - ψ(a₋) + ψ(b₋))`, where
`a₊ = (s + ir)/2`, `b₊ = (1 - s + ir)/2`, `a₋ = (s - ir)/2`, `b₋ = (1 - s - ir)/2`.
Each pair `a, b` differs by `s - 1/2`, and the segment between them stays at distance
`≥ (σ₀/4)(1 + |r|)/(1 + |y|)` from `0`; so the mean value theorem with `|ψ'(z)| ≪ 1/|z|`
bounds `L`, and `ψ'(z) = 1/z + O(|z|^{-2})` bounds `L'`.
-/

open Filter Topology Set Metric

namespace Young.Hybrid





theorem digC_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ digC δ := by unfold digC; positivity









/-! ### Distance from `0` along the segments -/











/-! ### Derivatives -/























/-! ### Bounds for `L` and `L'` -/









/-! ### The derivative bounds -/





end Young.Hybrid



open Filter Topology Set Metric
open Young
open Young.Hybrid

/-- `|ψ'(b) - ψ'(a)| ≤ (|b - a| + 2C)/m²` when `|a|, |b| ≥ m`. -/
theorem solution {δ m : ℝ} (hδ : 0 < δ) (hm0 : 0 < m) {a b : ℂ}
    (ha : δ ≤ a.re) (hb : δ ≤ b.re) (hma : m ≤ ‖a‖) (hmb : m ≤ ‖b‖) :
    ‖deriv Complex.digamma b - deriv Complex.digamma a‖ ≤ (‖b - a‖ + 2 * digC δ) / m ^ 2 := by
  have ha0 := ne_zero_of_re_pos (hδ.trans_le ha)
  have hb0 := ne_zero_of_re_pos (hδ.trans_le hb)
  have hA := norm_deriv_digamma_sub_inv_le hδ ha
  have hB := norm_deriv_digamma_sub_inv_le hδ hb
  rw [← digC] at hA hB
  have hC0 := digC_nonneg hδ
  have e : deriv Complex.digamma b - deriv Complex.digamma a =
      (1 / b - 1 / a) + (deriv Complex.digamma b - 1 / b) - (deriv Complex.digamma a - 1 / a) := by
    ring
  rw [e]
  have hn1 := norm_sub_le ((1 / b - 1 / a) + (deriv Complex.digamma b - 1 / b))
    (deriv Complex.digamma a - 1 / a)
  have hn2 := norm_add_le (1 / b - 1 / a) (deriv Complex.digamma b - 1 / b)
  have hm2 : m ^ 2 ≤ ‖a‖ * ‖b‖ := by rw [pow_two]; exact mul_le_mul hma hmb hm0.le (by positivity)
  have h1 : ‖1 / b - 1 / a‖ ≤ ‖b - a‖ / m ^ 2 := by
    have : 1 / b - 1 / a = -(b - a) / (a * b) := by field_simp; ring
    rw [this, norm_div, norm_neg, norm_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hm2
  have h2 : digC δ / ‖b‖ ^ 2 ≤ digC δ / m ^ 2 :=
    div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ hm0.le hmb 2)
  have h3 : digC δ / ‖a‖ ^ 2 ≤ digC δ / m ^ 2 :=
    div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ hm0.le hma 2)
  have h4 : (‖b - a‖ + 2 * digC δ) / m ^ 2 = ‖b - a‖ / m ^ 2 + digC δ / m ^ 2 + digC δ / m ^ 2 := by
    ring
  linarith
