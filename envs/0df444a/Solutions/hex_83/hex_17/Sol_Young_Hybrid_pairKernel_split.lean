-- Prove2me | solution 1 for Young.Hybrid.pairKernel_split
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:35:24.414354+00:00
-- url     : https://prove2.me/submissions/10522a00-3436-4c97-9060-6090c641a121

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
import Theorems.hex_2b.hex_2b.Thm_Young_Hybrid_pairKernel_mob
import Theorems.hex_ef.hex_98.Thm_Young_Hybrid_piece_split
import Theorems.hex_17.hex_8c.Thm_Young_Hybrid_primeProd_pos
import Theorems.hex_bb.hex_d3.Thm_Young_Hybrid_sum_mob_polar0
import Theorems.hex_08.hex_3e.Thm_Young_Hybrid_xc_pos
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





theorem gN_pos {N : ℝ} (hN : 0 < N) {M : ℕ} {t₁ t₂ : Finset ℕ} (h₁ : t₁ ⊆ M.primeFactors)
    (h₂ : t₂ ⊆ M.primeFactors) : 0 < gN N t₁ t₂ := by
  unfold gN
  have := primeProd_pos h₁; have := primeProd_pos h₂
  positivity





/-! ### Truncation -/













end Young.Hybrid



open Complex MeasureTheory Finset
open Young
open Young.Hybrid

/-- **The split of an off-diagonal pair kernel**: the elementary polar term over `ab ≤ Y`, plus,
for each Möbius piece `(t₁, t₂)` truncated at `Ys t₁ t₂ ≤ Y`, the polar terms between `Ys` and `Y`,
the shifted line `Re s = 1 - ε` and the tail. -/
theorem solution {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M)
    {χs : DirichletCharacter ℂ q} (hp : χs.IsPrimitive) (he : χs.Even) (h1 : χs ≠ 1) (u : ℝ)
    {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) {Y : ℝ}
    (Ys : Finset ℕ → Finset ℕ → ℝ) (hY : ∀ t₁ t₂, Ys t₁ t₂ ≤ Y) :
    pairKernel (DirichletCharacter.changeLevel hqM χs) u N =
      ∑ c ∈ copLe Y, pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
          (gwM ((1 / 2 : ℝ) : ℂ) * (((N / xc c : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
            (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) +
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset, mobCoef χs u t₁ t₂ *
        (-∑ c ∈ copLe Y \ copLe (Ys t₁ t₂), pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
            polar0 M χs u (gN N t₁ t₂) (xc c) +
          ∑ c ∈ copLe (Ys t₁ t₂), pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
            dualW q M χs u (gN N t₁ t₂) (1 - ε) (xc c) +
          ∑' c : CopPair, (if c ∈ copLe (Ys t₁ t₂) then 0 else
            pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
              dualW q M χs u (gN N t₁ t₂) (-ε) (xc c))) := by
  set χ := DirichletCharacter.changeLevel hqM χs
  rw [pairKernel_mob hqM hp he h1 u hN hε hε2.le]
  have hpc : ∀ t₁ ∈ M.primeFactors.powerset, ∀ t₂ ∈ M.primeFactors.powerset,
      mobCoef χs u t₁ t₂ * ∑' c : CopPair, pairCoef χ u c.1 *
          dualW q M χs u (gN N t₁ t₂) (-ε) (xc c) =
        ∑ c ∈ copLe Y, pairCoef χ u c.1 * (mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) (xc c)) +
        mobCoef χs u t₁ t₂ *
          (-∑ c ∈ copLe Y \ copLe (Ys t₁ t₂), pairCoef χ u c.1 * polar0 M χs u (gN N t₁ t₂) (xc c) +
            ∑ c ∈ copLe (Ys t₁ t₂), pairCoef χ u c.1 * dualW q M χs u (gN N t₁ t₂) (1 - ε) (xc c) +
            ∑' c : CopPair, (if c ∈ copLe (Ys t₁ t₂) then 0 else
              pairCoef χ u c.1 * dualW q M χs u (gN N t₁ t₂) (-ε) (xc c))) := by
    intro t₁ h₁ t₂ h₂
    rw [piece_split χs χ u (gN_pos hN (mem_powerset.1 h₁) (mem_powerset.1 h₂)) hε hε2 (hY t₁ t₂)]
    have : ∑ c ∈ copLe Y, pairCoef χ u c.1 * (mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) (xc c)) =
        mobCoef χs u t₁ t₂ * ∑ c ∈ copLe Y, pairCoef χ u c.1 * polar0 M χs u (gN N t₁ t₂) (xc c) := by
      rw [mul_sum]; exact sum_congr rfl fun c _ ↦ by ring
    rw [this]
    ring
  rw [sum_congr rfl fun t₁ h₁ ↦ sum_congr rfl fun t₂ h₂ ↦ hpc t₁ h₁ t₂ h₂]
  simp only [sum_add_distrib]
  congr 1
  have hr : ∀ c ∈ copLe Y, pairCoef χ u c.1 *
      (gwM ((1 / 2 : ℝ) : ℂ) * (((N / xc c : ℝ)) : ℂ) ^ (((1 / 2 : ℝ) : ℂ)) *
        (∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹)) / 2) =
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset,
        pairCoef χ u c.1 * (mobCoef χs u t₁ t₂ * polar0 M χs u (gN N t₁ t₂) (xc c)) := by
    intro c _
    rw [← sum_mob_polar0 χs u hN (xc_pos c), mul_sum]
    exact sum_congr rfl fun t₁ _ ↦ by rw [mul_sum]
  rw [sum_congr rfl hr]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun t₁ _ ↦ by rw [sum_comm]
