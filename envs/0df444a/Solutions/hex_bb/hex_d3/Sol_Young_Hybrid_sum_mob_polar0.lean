-- Prove2me | solution 1 for Young.Hybrid.sum_mob_polar0
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:50:58.111435+00:00
-- url     : https://prove2.me/submissions/04ae7bb9-9a38-4262-b692-37ac527e243e

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_ec.hex_51.Thm_Young_Hybrid_eulerFac_expand
import Theorems.hex_a8.hex_b5.Thm_Young_Hybrid_eulerFac_ne_zero
import Theorems.hex_4d.hex_3b.Thm_Young_Hybrid_natMul_cpow
import Theorems.hex_17.hex_8c.Thm_Young_Hybrid_primeProd_pos
import Mathlib

/-!
# The split of an off-diagonal pair kernel (Theorem 1.5, stage E)

Combining the dual expansion, the Möbius expansion of the Euler factors and the shift past
`s = 1/2`, an off-diagonal pair kernel is the elementary polar term plus three error pieces
(`pairKernel_split`).
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid







/-! ### The dual weights -/













/-! ### Splitting a `tsum` along a finite set -/











/-! ### Truncation -/













end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

/-- **The polar terms recombine**: `Σ_{t₁,t₂} c(t₁,t₂) P(N/(g₁g₂), x) = w̃(1/2) (N/x)^{1/2} ∏ (1 - 1/p)/2`. -/
theorem solution {q M : ℕ} (χs : DirichletCharacter ℂ q) (u : ℝ) {N : ℝ} (hN : 0 < N)
    {x : ℕ} (hx : 0 < x) :
    ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
        mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) x =
      gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
        (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2 := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have key : ∀ t₁ ∈ M.primeFactors.powerset, ∀ t₂ ∈ M.primeFactors.powerset,
      mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) x =
        ((∏ p ∈ t₁, -χs p) * ((primeProd t₁ : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) - (u : ℂ) * I))) *
          ((∏ p ∈ t₂, -χs⁻¹ p) * ((primeProd t₂ : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + (u : ℂ) * I))) *
          (gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
            H0 M χs u (1 / 2) * (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) := by
    intro t₁ h₁ t₂ h₂
    have g1 := primeProd_pos (mem_powerset.1 h₁)
    have g2 := primeProd_pos (mem_powerset.1 h₂)
    have hg1 : ((primeProd t₁ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 g1.ne'
    have hg2 : ((primeProd t₂ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 g2.ne'
    have hsplit : (((gN N t₁ t₂ / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) =
        (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
          (((primeProd t₁ : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) * ((primeProd t₂ : ℕ) : ℂ) ^ (-(1 / 2 : ℂ))) := by
      have e : gN N t₁ t₂ / x = (N / x) / ((primeProd t₁ * primeProd t₂ : ℕ) : ℝ) := by
        unfold gN; ring
      rw [e, ofReal_div, div_cpow_ofReal_nonneg (by positivity) (by positivity), ofReal_natCast,
        ← natMul_cpow, div_eq_mul_inv, ← cpow_neg]
      push_cast
      ring_nf
    unfold mobCoef polar0
    rw [hsplit]
    have c1 : ((primeProd t₁ : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) - (u : ℂ) * I)) =
        ((primeProd t₁ : ℕ) : ℂ) ^ ((u : ℂ) * I) * ((primeProd t₁ : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [← cpow_add _ _ hg1]; ring_nf
    have c2 : ((primeProd t₂ : ℕ) : ℂ) ^ (-((1 / 2 : ℂ) + (u : ℂ) * I)) =
        ((primeProd t₂ : ℕ) : ℂ) ^ (-((u : ℂ) * I)) * ((primeProd t₂ : ℕ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [← cpow_add _ _ hg2]; ring_nf
    rw [c1, c2]
    ring
  rw [sum_congr rfl fun t₁ h₁ ↦ sum_congr rfl fun t₂ h₂ ↦ key t₁ h₁ t₂ h₂]
  simp only [← sum_mul]
  rw [← sum_mul_sum, ← eulerFac_expand, ← eulerFac_expand]
  have hE : eulerFac M χs (1 / 2 - (u : ℂ) * I) * eulerFac M χs⁻¹ (1 / 2 + (u : ℂ) * I) *
      H0 M χs u (1 / 2) = 1 := by
    unfold H0
    rw [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
    exact mul_inv_cancel₀ (mul_ne_zero (eulerFac_ne_zero M χs (by simp))
      (eulerFac_ne_zero M χs⁻¹ (by simp)))
  linear_combination (gwM ((1 / 2 : ℝ) : ℂ) * (((N / x : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
    (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) * hE
