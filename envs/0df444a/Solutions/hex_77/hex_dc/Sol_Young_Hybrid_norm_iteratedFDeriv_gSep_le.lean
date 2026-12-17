-- Prove2me | solution 1 for Young.Hybrid.norm_iteratedFDeriv_gSep_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:57:44.540376+00:00
-- url     : https://prove2.me/submissions/b2c0e97f-4fa0-4892-85c5-1886e4ace88b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Theorems.hex_5a.hex_2a.Thm_Young_Hybrid_abs_iteratedDeriv_hSep_le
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





theorem contDiff_hSep (R : ℝ) : ContDiff ℝ ∞ (hSep R) := by
  unfold hSep
  fun_prop







theorem norm_iteratedFDeriv_comp_reCLM_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} (hφ : ContDiff ℝ ∞ φ) (i : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ i (φ ∘ reCLM) z‖ ≤ ‖iteratedFDeriv ℝ i φ z.re‖ := by
  rw [reCLM.iteratedFDeriv_comp_right hφ z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp [reCLM_norm]

theorem norm_iteratedFDeriv_comp_imCLM_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : ℝ → F} (hφ : ContDiff ℝ ∞ φ) (i : ℕ) (z : ℂ) :
    ‖iteratedFDeriv ℝ i (φ ∘ imCLM) z‖ ≤ ‖iteratedFDeriv ℝ i φ z.im‖ := by
  rw [imCLM.iteratedFDeriv_comp_right hφ z (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans (le_of_eq ?_)
  simp [imCLM_norm]





























































end Young.Hybrid



open MeasureTheory Set Complex FourierTransform Filter Topology
open scoped ContDiff
open Young
open Young.Hybrid

/-- **`‖D^i g(z)‖ ≤ 80^i`** at the points with `e^{Re z} ≤ 8` and `0 ≤ h(Im z) ≤ 4`. -/
theorem solution {R : ℝ} (hR : 0 < R) {z : ℂ} (hx : Real.exp z.re ≤ 8)
    (hh0 : 0 ≤ hSep R z.im) (hh : hSep R z.im ≤ 4) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (gSep R) z‖ ≤ 80 ^ i := by
  have hg : gSep R = fun z ↦ (Real.exp ∘ reCLM) z * (hSep R ∘ imCLM) z := rfl
  rw [hg]
  refine (norm_iteratedFDeriv_mul_le (Real.contDiff_exp.comp reCLM.contDiff)
    ((contDiff_hSep R).comp imCLM.contDiff) z (by exact_mod_cast le_top)).trans ?_
  have hA : ∀ a, ‖iteratedFDeriv ℝ a (Real.exp ∘ reCLM) z‖ ≤ 8 := fun a ↦ by
    refine (norm_iteratedFDeriv_comp_reCLM_le Real.contDiff_exp a z).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact hx
  have hB : ∀ b, ‖iteratedFDeriv ℝ b (hSep R ∘ imCLM) z‖ ≤ 5 := fun b ↦ by
    refine (norm_iteratedFDeriv_comp_imCLM_le (contDiff_hSep R) b z).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact abs_iteratedDeriv_hSep_le hR hh hh0 b
  calc ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * ‖iteratedFDeriv ℝ a (Real.exp ∘ reCLM) z‖ *
        ‖iteratedFDeriv ℝ (i - a) (hSep R ∘ imCLM) z‖
      ≤ ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) * 8 * 5 := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        gcongr
        · exact hA a
        · exact hB _
    _ = 40 * 2 ^ i := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        have := Nat.sum_range_choose i
        rw [show ∑ a ∈ Finset.range (i + 1), (i.choose a : ℝ) = 2 ^ i by exact_mod_cast this]
        ring
    _ ≤ 80 ^ i := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
        rw [pow_add, pow_add, pow_one, pow_one]
        have : (2 : ℝ) ^ j ≤ 80 ^ j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j]
