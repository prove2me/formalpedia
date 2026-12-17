-- Prove2me | solution 1 for Young.Hybrid.norm_eulerFac_ge
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:26:07.339932+00:00
-- url     : https://prove2.me/submissions/c74e45f0-0714-40d3-bc08-2d664f98e797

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

theorem solution {q : ℕ} (M : ℕ) (χs : DirichletCharacter ℂ q) {w : ℂ} (hw : 1 ≤ w.re) :
    (1 / 2 : ℝ) ^ #M.primeFactors ≤ ‖eulerFac M χs w‖ := by
  unfold eulerFac
  rw [norm_prod, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ ↦ by norm_num) fun p hp ↦ ?_
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hn : ‖χs p * (p : ℂ) ^ (-w)‖ ≤ 1 / 2 := by
    rw [norm_mul, norm_natCast_cpow_of_pos (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).pos), neg_re]
    have h1 : (p : ℝ) ^ (-w.re) ≤ (p : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [Real.rpow_neg_one] at h1
    have h2 : (p : ℝ)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    calc ‖χs p‖ * (p : ℝ) ^ (-w.re) ≤ 1 * (p : ℝ) ^ (-w.re) :=
          mul_le_mul_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
      _ ≤ 1 / 2 := by linarith
  have := norm_sub_norm_le (1 : ℂ) (χs p * (p : ℂ) ^ (-w))
  rw [norm_one] at this
  linarith
