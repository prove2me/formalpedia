-- Prove2me | solution 1 for Young.Hybrid.eulerFac_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:33:06.891864+00:00
-- url     : https://prove2.me/submissions/9ea7edb0-bdc4-4d49-9f72-c22d885913ab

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

theorem solution {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {w : ℂ} (hw : 0 < w.re) :
    eulerFac M χs w ≠ 0 := by
  unfold eulerFac
  refine Finset.prod_ne_zero_iff.2 fun p hp ↦ sub_ne_zero.2 fun h ↦ ?_
  have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hn : ‖χs p * (p : ℂ) ^ (-w)‖ < 1 := by
    rw [norm_mul, norm_natCast_cpow_of_pos (by omega), neg_re]
    have : (p : ℝ) ^ (-w.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp1) (by linarith)
    calc ‖χs p‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
      _ < 1 := by linarith
  rw [← h, norm_one] at hn
  exact lt_irrefl _ hn
