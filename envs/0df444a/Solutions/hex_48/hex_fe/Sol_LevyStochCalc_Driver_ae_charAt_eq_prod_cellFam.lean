-- Prove2me | solution 1 for LevyStochCalc.Driver.ae_charAt_eq_prod_cellFam
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T02:57:23.282679+00:00
-- url     : https://prove2.me/submissions/bae27d1b-6fe4-4de9-9b6f-c8671a980741

import Definitions.hex_cc.hex_11.Def_SourceProof_9515dd3e42bfbfd6da3f4172

import Definitions.hex_78.hex_41.Def_LevyStochCalc_Driver_JointGrid_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The joint character of a grid of cells

Counts are additive over the cells of a grid, so the Poisson character at a grid point is the
product of the characters of the families cut by the cells. Pairing that product with the
character of the Brownian increments along the same grid gives the joint grid character, which
the induction of the joint predictable representation consumes one cell at a time.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace LevyStochCalc.Driver

open LevyStochCalc.Poisson LevyStochCalc.Poisson.Compensated
open LevyStochCalc.Brownian LevyStochCalc.Brownian.Ito

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ι : Type*} [Fintype ι]

section CellFamily

omit [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E] in

theorem _root_.solution (N : PoissonRandomMeasure P ν) (w : ι → ℝ)
    {Bfam : ι → Set (ℝ × E)} (hBm : ∀ j, MeasurableSet (Bfam j)) {A : Set E}
    (hA : MeasurableSet A) (hAν : ν A ≠ ⊤) {T : ℝ}
    (hBsub : ∀ j, Bfam j ⊆ Set.Ioc (0 : ℝ) T ×ˢ A) {τ : ℕ → ℝ} (hτ0 : τ 0 = 0) {n : ℕ}
    (hτ : ∀ k, k < n → τ k ≤ τ (k + 1)) :
    ∀ᵐ ω ∂P, charAt N w Bfam (τ n) ω
      = ∏ k ∈ Finset.range n, charAt N w (cellFam Bfam τ k) (τ (k + 1)) ω := by
  first
  | exact Prove2MeSourceProof.h_9515dd3e42bfbfd6da3f4172
  | apply Prove2MeSourceProof.h_9515dd3e42bfbfd6da3f4172 <;> assumption

