-- Prove2me | solution 1 for Young.Hybrid.fSep_ptSep
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:55:52.554677+00:00
-- url     : https://prove2.me/submissions/2aa72e90-0a90-430c-895a-55d02f056082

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













































































end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

/-- **The separated weight at `(m₁, m₂)`**: `fSep(ptSep) = v(m₂/M) ψ_s((m₁ - m₂)/V)`, and
`ψ_s(y) = ω₀(y) y^{s-1}` for `y > 0` (`psiSep_eq_cpow`). -/
theorem solution (v ω₀ : ℝ → ℝ) (s : ℂ) {M V m₁ m₂ : ℝ} (hM : 0 < M) (hV : 0 < V)
    (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    fSep v ω₀ (V / M) s (ptSep M V m₁ m₂) = (v (m₂ / M) : ℂ) * psiSep ω₀ s ((m₁ - m₂) / V) := by
  have hR : 0 < V / M := div_pos hV hM
  have hL : 0 < min (V / M) 1 := lt_min hR one_pos
  have hre : (ptSep M V m₁ m₂).re = Real.log (m₂ / M) := rfl
  have him : (ptSep M V m₁ m₂).im =
      (Real.log (m₁ / m₂) - Real.log (1 + V / M / 16)) / min (V / M) 1 := rfl
  have hexp : Real.exp (Real.log (m₂ / M)) = m₂ / M := Real.exp_log (div_pos h₂ hM)
  have hc : 0 < 1 + V / M / 16 := by positivity
  have hE : (1 + V / M / 16) * Real.exp (min (V / M) 1 *
      ((Real.log (m₁ / m₂) - Real.log (1 + V / M / 16)) / min (V / M) 1)) = m₁ / m₂ := by
    rw [mul_div_cancel₀ _ hL.ne', Real.exp_sub, Real.exp_log (div_pos h₁ h₂), Real.exp_log hc]
    field_simp
  unfold fSep gSep hSep
  rw [hre, him, hexp, hE]
  congr 2
  field_simp
