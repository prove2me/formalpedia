-- Prove2me | solution 1 for Young.Hybrid.one_add_norm_pow_mul_norm_fourier_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:48:14.024218+00:00
-- url     : https://prove2.me/submissions/2de37b12-bbab-4c16-b790-74ec381a25b0

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Theorems.hex_0b.hex_1f.Thm_Young_Hybrid_norm_fourier_le_integral_norm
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





theorem integrable_norm_iteratedFDeriv {f : ℂ → ℂ} (h₁ : HasCompactSupport f)
    (h₂ : ContDiff ℝ ∞ f) (n : ℕ) : Integrable fun v ↦ ‖iteratedFDeriv ℝ n f v‖ :=
  ((h₂.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).integrable_of_hasCompactSupport
    (h₁.iteratedFDeriv n).norm





/-! ### The separated weight

With `R = V/M` and `L = min(R, 1)`, put `x = log(m₂/M)` and `ζ = (log(m₁/m₂) - log(1 + R/16))/L`.
Then `(m₁ - m₂)/V = e^x h(ζ)` with `h(ζ) = ((1 + R/16) e^{Lζ} - 1)/R`, and the weight
`v(m₂/M) ω₀((m₁-m₂)/V) ((m₁-m₂)/V)^{s-1}` becomes `fSep(x + iζ)`, a smooth function supported in a
fixed box whose derivatives are `≪ (1 + |s|)^4`, uniformly in `M`, `V` and `T`. -/













































































end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

/-- **Decay of the Fourier transform**:
`(1 + ‖w‖)^4 ‖𝓕f(w)‖ ≤ 136 ∑_{j ≤ 4} ∫ ‖D^j f‖`. -/
theorem solution {f : ℂ → ℂ} (h₁ : HasCompactSupport f)
    (h₂ : ContDiff ℝ ∞ f) (w : ℂ) :
    (1 + ‖w‖) ^ 4 * ‖𝓕 f w‖ ≤
      136 * ∑ j ∈ Finset.range 5, ∫ v, ‖iteratedFDeriv ℝ j f v‖ := by
  have hint : ∀ k n : ℕ, k ≤ (0 : ℕ∞) → n ≤ ((4 : ℕ) : ℕ∞) →
      Integrable (fun v ↦ ‖v‖ ^ k * ‖iteratedFDeriv ℝ n f v‖) := by
    intro k n hk _
    have hk0 : k = 0 := by exact_mod_cast nonpos_iff_eq_zero.1 hk
    subst hk0
    simpa using integrable_norm_iteratedFDeriv h₁ h₂ n
  have h4 := Real.pow_mul_norm_iteratedFDeriv_fourier_le (h₂.of_le (by exact_mod_cast le_top))
    hint (k := 0) (n := 4) le_rfl le_rfl w
  have h0 : ‖𝓕 f w‖ ≤ ∫ v, ‖f v‖ := Young.Hybrid.norm_fourier_le_integral_norm f w
  simp only [pow_zero, one_mul, zero_add, Finset.range_one, Finset.singleton_product,
    Finset.sum_map, Function.Embedding.sectR_apply, mul_zero, iteratedFDeriv_zero_eq_comp,
    Function.comp_apply, norm_iteratedFDeriv_zero, LinearIsometryEquiv.norm_map,
    Function.Embedding.sectR_apply] at h4
  norm_num at h4
  have hI : ∀ j, 0 ≤ ∫ v, ‖iteratedFDeriv ℝ j f v‖ := fun j ↦
    integral_nonneg fun _ ↦ norm_nonneg _
  have hf0 : ∫ v, ‖f v‖ = ∫ v, ‖iteratedFDeriv ℝ 0 f v‖ := by
    simp [norm_iteratedFDeriv_zero]
  set SS := ∑ j ∈ Finset.range 5, ∫ v, ‖iteratedFDeriv ℝ j f v‖
  have hle0 : ∫ v, ‖f v‖ ≤ SS := by
    rw [hf0]
    exact Finset.single_le_sum (fun j _ ↦ hI j) (by simp)
  have hpow : (1 + ‖w‖) ^ 4 ≤ 8 * (1 + ‖w‖ ^ 4) := by
    have hw := norm_nonneg w
    nlinarith [sq_nonneg (‖w‖ - 1), sq_nonneg (‖w‖ ^ 2 - 1), sq_nonneg (‖w‖ + 1),
      mul_nonneg hw (sq_nonneg (‖w‖ - 1)), mul_nonneg (mul_nonneg hw hw) (sq_nonneg (‖w‖ - 1))]
  have hF := norm_nonneg (𝓕 f w)
  calc (1 + ‖w‖) ^ 4 * ‖𝓕 f w‖ ≤ 8 * (1 + ‖w‖ ^ 4) * ‖𝓕 f w‖ :=
        mul_le_mul_of_nonneg_right hpow hF
    _ = 8 * ‖𝓕 f w‖ + 8 * (‖w‖ ^ 4 * ‖𝓕 f w‖) := by ring
    _ ≤ 8 * SS + 8 * (16 * SS) := by
        have h4' : ‖w‖ ^ 4 * ‖𝓕 f w‖ ≤ 16 * SS := h4.trans (le_of_eq (by rfl))
        linarith [h0.trans hle0]
    _ = 136 * SS := by ring
