-- Prove2me | solution 1 for LevyStochCalc.Poisson.markedPredictable_charIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:11:13.137571+00:00
-- url     : https://prove2.me/submissions/65783802-96ad-489d-98c2-be6f92176d0d

import Definitions.hex_5f.hex_02.Def_SourceProof_ac442bc7d640aae9c9b7360e

import Definitions.hex_49.hex_e1.Def_LevyStochCalc_Poisson_CharacterIntegrand_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The predictable integrand of the jump chain rule

For a simple integrand carried by a window of finite mark measure the integrand of the jump chain
rule has an exact predictable form: the strictly-past window sum is replaced by its predictable
representative and the deterministic factors are predictable because they are carried by the
window. The integrand is bounded by twice the indicator of the window, so its real and imaginary
parts are admissible for the compensated integral.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Poisson

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]
  {ι : Type*} [Fintype ι]

section Integrand

variable (N : PoissonRandomMeasure P ν)

theorem _root_.solution {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}
    (hℱ : IsPoissonFiltration N ℱ) (w : ι → ℝ) {Bfam : ι → Set (ℝ × E)}
    (hBm : ∀ j, MeasurableSet (Bfam j)) {A : Set E} (hA : MeasurableSet A) (hAν : ν A ≠ ⊤)
    {T : ℝ} (hBsub : ∀ j, Bfam j ⊆ Set.Ioc (0 : ℝ) T ×ˢ A) :
    Probability.MarkedPredictable ℱ ν (charIntegrand N w Bfam A T) := by
  first
  | exact Prove2MeSourceProof.h_ac442bc7d640aae9c9b7360e
  | apply Prove2MeSourceProof.h_ac442bc7d640aae9c9b7360e <;> assumption

