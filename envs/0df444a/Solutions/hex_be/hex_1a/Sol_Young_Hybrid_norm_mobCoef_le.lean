-- Prove2me | solution 1 for Young.Hybrid.norm_mobCoef_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:50:00.941202+00:00
-- url     : https://prove2.me/submissions/6d63546d-0a73-45e1-b611-f0e52bc1fa28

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
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_17.hex_8c.Thm_Young_Hybrid_primeProd_pos
import Mathlib

set_option maxHeartbeats 1600000

/-!
# Möbius expansion of the Euler factors in the dual (Theorem 1.5, stage E)

`E(w) = ∏_{p | M} (1 - χ*(p) p^{-w}) = Σ_{t ⊆ {p | M}} (∏_{p ∈ t} -χ*(p)) g_t^{-w}`, `g_t = ∏_{p ∈ t} p`.
Expanding the numerator `E(s - iu) E'(s + iu)` of `R(s, u)` writes the dual factor `D` as a finite
combination of the numerator-free factors `D₀` at the shifted lengths `N / (g₁ g₂)`
(`dualFac_expand`). This is Young's `g`-variable, which lets each piece be truncated at its own
dual length.
-/

open Complex MeasureTheory Finset

namespace Young.Hybrid































end Young.Hybrid



set_option maxHeartbeats 1600000
open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem solution {q : ℕ} (χs : DirichletCharacter ℂ q) (u : ℝ) {M : ℕ} {t₁ t₂ : Finset ℕ}
    (ht₁ : t₁ ⊆ M.primeFactors) (ht₂ : t₂ ⊆ M.primeFactors) :
    ‖mobCoef χs u t₁ t₂‖ ≤ 1 := by
  unfold mobCoef
  rw [norm_mul, norm_mul, norm_mul, norm_prod, norm_prod]
  have h1 : ‖((primeProd t₁ : ℕ) : ℂ) ^ ((u : ℂ) * I)‖ ≤ 1 := by
    rw [norm_natCast_cpow_of_pos (primeProd_pos ht₁)]; simp
  have h2 : ‖((primeProd t₂ : ℕ) : ℂ) ^ (-((u : ℂ) * I))‖ ≤ 1 := by
    rw [norm_natCast_cpow_of_pos (primeProd_pos ht₂)]; simp
  have p1 : ∏ p ∈ t₁, ‖-χs p‖ ≤ 1 :=
    prod_le_one (fun _ _ ↦ norm_nonneg _) fun p _ ↦ by
      rw [norm_neg]; exact DirichletCharacter.norm_le_one _ _
  have p2 : ∏ p ∈ t₂, ‖-χs⁻¹ p‖ ≤ 1 :=
    prod_le_one (fun _ _ ↦ norm_nonneg _) fun p _ ↦ by
      rw [norm_neg]; exact DirichletCharacter.norm_le_one _ _
  calc (∏ p ∈ t₁, ‖-χs p‖) * (∏ p ∈ t₂, ‖-χs⁻¹ p‖) *
        ‖((primeProd t₁ : ℕ) : ℂ) ^ ((u : ℂ) * I)‖ * ‖((primeProd t₂ : ℕ) : ℂ) ^ (-((u : ℂ) * I))‖
      ≤ 1 * 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num
