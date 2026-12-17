-- Prove2me | solution 1 for Young.Hybrid.abs_iteratedDeriv_hSep_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:51:03.310834+00:00
-- url     : https://prove2.me/submissions/e3320bd0-e56b-43b7-9e49-c7e73ef785f7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Mathlib

/-!
# Separation of variables (blueprint, Lemma 5.2′, stage 5): the Fourier tools

A weight `F(m₁, m₂)` that couples `m₁` and `m₂` is separated by Fourier inversion in the log
variables. We work on `ℂ ≅ ℝ²` as a real inner product space, with `⟪w, z⟫ = w.re z.re + w.im z.im`.

* `fourier_inversion_of_compact`: a smooth compactly supported `f : ℂ → ℂ` satisfies
  `f z = ∫ e(⟪w, z⟫) 𝓕f(w) dw`, with `𝓕f` integrable.
* `one_add_norm_pow_mul_norm_fourier_le`: `(1 + ‖w‖)^4 ‖𝓕f(w)‖ ≤ 136 ∑_{j ≤ 4} ∫ ‖D^j f‖`.
* `integral_norm_le_of_support`: if `‖g‖ ≤ B` and `g` vanishes off a set `S` of finite measure,
  then `∫ ‖g‖ ≤ vol(S) B`.

The weight of the blueprint, `v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}`, is `fSep` at the point
`ptSep M V m₁ m₂ = log(m₂/M) + iζ`, `ζ = (log(m₁/m₂) - log(1 + R/16))/min(R, 1)`, `R = V/M`
(`fSep_ptSep`). In these coordinates the weight is supported in a fixed box and all its
derivatives up to order 4 are `≪ (1 + |s|)^4`, uniformly in `M`, `V` (`exists_bound_fSep`). So:

* `separation`: `fSep = 𝓕⁻(𝓕 fSep)`, `𝓕 fSep` is integrable, and
  `(1 + ‖w‖)^4 |𝓕 fSep(w)| ≤ C (1 + |s|)^4` for `0 ≤ Re s ≤ 2`.

Since `e(⟪w, ptSep⟫) = (m₂/M)^{2πi w.re} ((m₁/m₂)/(1 + R/16))^{2πi w.im / L}`, this writes the
weight as `∫ H(w) m₂^{iu} (m₁/m₂)^{iτ} dw` with `u = 2π w.re`, `τ = 2π w.im/L` and
`|H| = |𝓕 fSep|`. This is the blueprint's Lemma 5.2′, with `U = 1/L` for the τ-scale; the
`ŵ(T log(m₁/m₂))` factor is kept as the original `t`-integral instead of being folded into the
weight.
-/

open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff

namespace Young.Hybrid











/-! ### The separated weight

With `R = V/M` and `L = min(R, 1)`, put `x = log(m₂/M)` and `ζ = (log(m₁/m₂) - log(1 + R/16))/L`.
Then `(m₁ - m₂)/V = e^x h(ζ)` with `h(ζ) = ((1 + R/16) e^{Lζ} - 1)/R`, and the weight
`v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}` becomes `fSep(x + iζ)`, a smooth function supported in a
fixed box whose derivatives are `≪ (1 + |s|)^4`, uniformly in `M`, `V` and `T`. -/









theorem iteratedDeriv_hSep (R : ℝ) {b : ℕ} (hb : 0 < b) (ζ : ℝ) :
    iteratedDeriv b (hSep R) ζ =
      (min R 1) ^ b * ((1 + R / 16) * Real.exp (min R 1 * ζ)) / R := by
  have : hSep R = fun ζ ↦ (-1 / R) + ((1 + R / 16) / R) * Real.exp (min R 1 * ζ) := by
    ext ζ; unfold hSep; ring
  rw [this, iteratedDeriv_const_add hb, iteratedDeriv_const_mul_field,
    _root_.iteratedDeriv_exp_const_mul]
  ring



































































end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

/-- On the relevant set, `|h^{(b)}(ζ)| ≤ 5`. -/
theorem solution {R : ℝ} (hR : 0 < R) {ζ : ℝ} (hh : hSep R ζ ≤ 4)
    (hh0 : 0 ≤ hSep R ζ) (b : ℕ) : |iteratedDeriv b (hSep R) ζ| ≤ 5 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [iteratedDeriv_zero, abs_of_nonneg hh0]; linarith
  rw [iteratedDeriv_hSep R hb]
  have hL0 : 0 < min R 1 := lt_min hR one_pos
  have hL1 : min R 1 ≤ 1 := min_le_right _ _
  have hLR : min R 1 ≤ R := min_le_left _ _
  have hE : (1 + R / 16) * Real.exp (min R 1 * ζ) / R = hSep R ζ + 1 / R := by
    unfold hSep; field_simp; ring
  have hpow : (min R 1) ^ b ≤ min R 1 := by
    calc (min R 1) ^ b ≤ (min R 1) ^ 1 := pow_le_pow_of_le_one hL0.le hL1 hb
      _ = min R 1 := pow_one _
  have hpos : 0 ≤ (min R 1) ^ b * ((1 + R / 16) * Real.exp (min R 1 * ζ)) / R := by positivity
  rw [abs_of_nonneg hpos, mul_div_assoc, hE, mul_add]
  have h1 : (min R 1) ^ b * hSep R ζ ≤ 4 := by
    calc (min R 1) ^ b * hSep R ζ ≤ 1 * 4 :=
          mul_le_mul (pow_le_one₀ hL0.le hL1) hh hh0 (by norm_num)
      _ = 4 := by norm_num
  have h2 : (min R 1) ^ b * (1 / R) ≤ 1 := by
    rw [mul_one_div, div_le_one hR]; linarith
  linarith
