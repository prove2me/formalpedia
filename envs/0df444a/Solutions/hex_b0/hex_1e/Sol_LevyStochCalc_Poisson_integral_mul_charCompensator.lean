-- Prove2me | solution 1 for LevyStochCalc.Poisson.integral_mul_charCompensator
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:02:33.277748+00:00
-- url     : https://prove2.me/submissions/a9249c33-1dac-4066-bd64-dfb8512f4ab3

import Definitions.hex_f5.hex_0a.Def_SourceProof_330381a3f4dc8c5fdcdefb8b

import Definitions.hex_7b.hex_23.Def_LevyStochCalc_Poisson_CharacterFubini_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The pairing with the compensator as a time integral of the pairings with the characters

The chain rule's integrand for the family cut at `t` factors as a deterministic mark times the
predictable exponential. Pairing a weight with the compensator and swapping the two integrals
therefore leaves, at each point of the window, the mark times the pairing of the weight with the
character at that time.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ι : Type*} [Fintype ι] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

section Fubini

omit [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E] in

theorem _root_.solution (N : PoissonRandomMeasure P ν)
    (hℱ : IsPoissonFiltration N ℱ) {r : Ω → ℝ} (hr1 : Integrable r P) (w : ι → ℝ)
    {Bfam : ι → Set (ℝ × E)} (hBm : ∀ j, MeasurableSet (Bfam j)) {A : Set E}
    (hA : MeasurableSet A) (hAν : ν A ≠ ⊤) {T : ℝ}
    (hBsub : ∀ j, Bfam j ⊆ Set.Ioc (0 : ℝ) T ×ˢ A) {t : ℝ} (htT : t ≤ T) :
    ∫ ω, (r ω : ℂ) * charCompensator N w Bfam A T t ω ∂P
      = ∫ q in Set.Ioc (0 : ℝ) T ×ˢ A,
          charMark w Bfam t q * ∫ ω, (r ω : ℂ) * charAt N w Bfam q.1 ω ∂P
          ∂(referenceIntensity ν) := by
  first
  | exact Prove2MeSourceProof.h_330381a3f4dc8c5fdcdefb8b
  | apply Prove2MeSourceProof.h_330381a3f4dc8c5fdcdefb8b <;> assumption

