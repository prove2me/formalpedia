-- Prove2me | solution 1 for Young.Hybrid.continuous_gammaFac_dual
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:01.227766+00:00
-- url     : https://prove2.me/submissions/f62d962e-5065-4789-830d-93cb223e07b7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_ad.hex_aa.Thm_Young_Hybrid_hasDerivAt_GammaR
import Mathlib

/-!
# The dual expansion of the pair kernel (Theorem 1.5, stage E)

For `χ` induced by a primitive even `χ* ≠ 1` mod `q`, shifting the pair kernel to `Re s = -ε`,
applying the functional equation and factoring the gcd gives
`K_χ(u) = Σ_{(a,b)=1} χ(a) \bar χ(b) (a/b)^{iu} (1/2π) ∫ w̃(s) D(s) (ab)^{s-1} dt`, `s = -ε + it`,
where `D(s) = N^s R(s,u) q^{1-2s} γ_{1-s}(u) L(2 - 2s, χ₀)` (`dual_expand`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid

/-! ### The Euler factor ratio -/











/-! ### `L(2 - 2s, χ₀)` and `γ_{1-s}` -/















/-! ### The dual factor -/







/-! ### The dual expansion -/







end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution {σ : ℝ} (hσ : σ < 1) (u : ℝ) :
    Continuous fun t : ℝ ↦ gammaFac (1 - ((σ : ℂ) + t * I)) u := by
  unfold gammaFac
  simp only [div_eq_mul_inv, mul_inv]
  have hG : ∀ c : ℝ, Continuous fun t : ℝ ↦ Complex.Gammaℝ (1 - ((σ : ℂ) + t * I) + c * I) := by
    intro c
    rw [continuous_iff_continuousAt]
    intro t
    have hre : 0 < (1 - ((σ : ℂ) + t * I) + c * I).re := by simp; linarith
    exact (hasDerivAt_GammaR hre).continuousAt.comp (f := fun t : ℝ ↦ 1 - ((σ : ℂ) + t * I) + c * I)
      (by fun_prop)
  have e : ∀ t : ℝ, 1 - ((σ : ℂ) + t * I) - (u : ℂ) * I =
      1 - ((σ : ℂ) + t * I) + ((-u : ℝ) : ℂ) * I := fun t ↦ by push_cast; ring
  simp only [e]
  have hi : ∀ f : ℝ → ℂ, Continuous f → Continuous fun t ↦ (Complex.Gammaℝ (f t))⁻¹ :=
    fun f hf ↦ Complex.differentiable_Gammaℝ_inv.continuous.comp hf
  exact ((hG u).mul (hG (-u))).mul ((hi _ (by fun_prop)).mul (hi _ (by fun_prop)))
