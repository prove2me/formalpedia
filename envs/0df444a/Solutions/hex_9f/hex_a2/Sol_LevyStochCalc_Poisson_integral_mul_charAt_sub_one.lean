-- Prove2me | solution 1 for LevyStochCalc.Poisson.integral_mul_charAt_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:04:34.609269+00:00
-- url     : https://prove2.me/submissions/bd0488a6-1ab9-45bb-a193-4c0066c96947

import Definitions.hex_76.hex_c5.Def_SourceProof_146f4516246fb102b7d6e6c1

import Definitions.hex_d3.hex_12.Def_LevyStochCalc_Poisson_CharacterCompensator_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Orthogonality removes the compensated integrals from the character's increment

For a square-integrable weight orthogonal to every compensated integral over the horizon, the
pairing with the character's increment `χ_t − 1` reduces to the pairing with the compensator: the
two compensated halves of the jump chain rule integrate to zero against the weight.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ι : Type*} [Fintype ι] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section Compensator

theorem _root_.solution (N : PoissonRandomMeasure P ν)
    (hℱ : IsPoissonFiltration N ℱ) {T : ℝ} (hT : 0 < T) {r : Ω → ℝ} (hr2 : MemLp r 2 P)
    (hperp : ∀ G : Compensated.MarkedHorizonIntegrand P ν ℱ T,
      ∫ ω, r ω * G.integral N hℱ ω ∂P = 0)
    (w : ι → ℝ) {Bfam : ι → Set (ℝ × E)} (hBm : ∀ j, MeasurableSet (Bfam j)) {A : Set E}
    (hA : MeasurableSet A) (hAν : ν A ≠ ⊤) (hBsub : ∀ j, Bfam j ⊆ Set.Ioc (0 : ℝ) T ×ˢ A)
    {t : ℝ} (htT : t ≤ T) :
    ∫ ω, (r ω : ℂ) * (charAt N w Bfam t ω - 1) ∂P
      = ∫ ω, (r ω : ℂ) * charCompensator N w Bfam A T t ω ∂P := by
  first
  | exact Prove2MeSourceProof.h_146f4516246fb102b7d6e6c1
  | apply Prove2MeSourceProof.h_146f4516246fb102b7d6e6c1 <;> assumption

