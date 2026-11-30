-- Prove2me | solution 1 for LevyStochCalc.Poisson.charPairing_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:01:37.56557+00:00
-- url     : https://prove2.me/submissions/fafb7da6-3e81-4136-9bcf-6d4a88d67e0d

import Definitions.hex_d3.hex_4f.Def_SourceProof_95e51344bd44d4c871be2f61

import Definitions.hex_9c.hex_9b.Def_LevyStochCalc_Poisson_CharacterVanish_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The pairing with the characters vanishes

For a square-integrable weight of mean zero orthogonal to every compensated integral over the
horizon, the pairing `u(t) = 𝔼[r · χ_t]` with the character of the window counts up to `t` is
bounded by `2 ν(A)` times its own running integral, so the Grönwall iteration makes it vanish on
`[0, T]`. The weight is therefore orthogonal to the character of every finite family of window
sets inside `(0, T] × A`.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  [MeasurableSpace.CountablyGenerated E] [MeasurableSingletonClass E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ι : Type*} [Fintype ι] {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

theorem _root_.solution (N : PoissonRandomMeasure P ν)
    (hℱ : IsPoissonFiltration N ℱ) {T : ℝ} (hT : 0 < T) {r : Ω → ℝ} (hr2 : MemLp r 2 P)
    (hr0 : ∫ ω, r ω ∂P = 0)
    (hperp : ∀ G : Compensated.MarkedHorizonIntegrand P ν ℱ T,
      ∫ ω, r ω * G.integral N hℱ ω ∂P = 0)
    (w : ι → ℝ) {Bfam : ι → Set (ℝ × E)} (hBm : ∀ j, MeasurableSet (Bfam j)) {A : Set E}
    (hA : MeasurableSet A) (hAν : ν A ≠ ⊤) (hBsub : ∀ j, Bfam j ⊆ Set.Ioc (0 : ℝ) T ×ˢ A)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    charPairing N w Bfam r t = 0 := by
  first
  | exact Prove2MeSourceProof.h_95e51344bd44d4c871be2f61
  | apply Prove2MeSourceProof.h_95e51344bd44d4c871be2f61 <;> assumption

