-- Prove2me | solution 1 for Young.Hybrid.pairKernel_mellin
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:56:46.427021+00:00
-- url     : https://prove2.me/submissions/541223bc-db60-429b-b068-a83742f5f4da

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_4a.hex_58.Thm_Young_Hybrid_lgw_sum_inversion
import Theorems.hex_62.hex_c4.Thm_Young_Hybrid_norm_pairCoef_le
import Theorems.hex_7c.hex_ca.Thm_Young_Hybrid_tsum_pairCoef
import Mathlib

/-!
# The pair kernel and its Mellin form (Theorem 1.5, stage E)

For a Dirichlet character `χ` mod `M`, `u ∈ ℝ` and `N > 0`, the *pair kernel* is
`K_χ(u) = Σ_{m,n ≥ 1} w(mn/N) χ(m) \bar χ(n) (m/n)^{iu}`.
After opening the square in `S_∞`, each pair of family members contributes `K_ξ(t₂ - t₁)` with
`ξ = \bar ψ₁ ψ₂`. Mellin inversion gives (`pairKernel_mellin`)
`K_χ(u) = (1/2π) ∫ w̃(2 + it) N^{2+it} L(2 + it - iu, χ) L(2 + it + iu, χ⁻¹) dt`.
-/

open Complex MeasureTheory

namespace Young.Hybrid















/-! ### Shifting to `Re s = -ε` off the diagonal -/





/-! ### The functional equation on `Re s = -ε` -/







end Young.Hybrid



open Complex MeasureTheory
open Young
open Young.Hybrid

/-- **Mellin form of the pair kernel.** -/
theorem solution {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) {N : ℝ}
    (hN : 0 < N) :
    pairKernel χ u N = 1 / (2 * Real.pi) * ∫ t : ℝ, gwM ((2 : ℝ) + t * I) *
      (N : ℂ) ^ ((2 : ℝ) + t * I) *
        (χ.LFunction ((2 : ℝ) + t * I - (u : ℂ) * I) *
          χ⁻¹.LFunction ((2 : ℝ) + t * I + (u : ℂ) * I)) := by
  have hsum : Summable fun i : ℕ × ℕ ↦ ‖pairCoef χ u i‖ *
      (((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) ^ (-(2 : ℝ)) := by
    have hb : Summable fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)) ^ (-(2 : ℝ)) :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by norm_num))
    have hp := hb.mul_of_nonneg hb (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    refine hp.of_nonneg_of_le (fun _ ↦ by positivity) fun i ↦ ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (norm_pairCoef_le χ u i)
  have hinv := lgw_sum_inversion (pairCoef χ u)
    (fun i : ℕ × ℕ ↦ ((i.1 + 1 : ℕ) : ℝ) * ((i.2 + 1 : ℕ) : ℝ)) (fun i ↦ by positivity) hN hsum
  rw [pairKernel, hinv]
  congr 2
  ext t
  rw [tsum_pairCoef χ u (by simp)]
