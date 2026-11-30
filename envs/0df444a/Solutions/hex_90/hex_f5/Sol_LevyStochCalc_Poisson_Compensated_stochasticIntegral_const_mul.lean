-- Prove2me | solution 1 for LevyStochCalc.Poisson.Compensated.stochasticIntegral_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:13:55.999203+00:00
-- url     : https://prove2.me/submissions/80a8ca2b-0e0d-4bad-8fc8-f909a96f7770

import Definitions.hex_1c.hex_f8.Def_SourceProof_607da3f21f7f718eec49c956

import Definitions.hex_1e.hex_78.Def_LevyStochCalc_Poisson_CompensatedLinear_F002

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Linearity of the compensated Poisson integral

The compensated integral is built as an `L²` limit of elementary integrals, which is not itself a
linear construction, so linearity comes from the isometries instead: they fix every squared
`L²`-distance among the integrals of two integrands and of their sum, and the parallelogram law
for the marked energies then forces the sum relation. The same three-distance argument gives the
scalar rule.
-/

open MeasureTheory
open scoped NNReal ENNReal

namespace LevyStochCalc.Poisson.Compensated

open LevyStochCalc.Brownian.Ito

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure E} [SigmaFinite ν]

section Parallelogram

variable {φ₁ φ₂ : Ω → ℝ → E → ℝ}

end Parallelogram

section Linearity

variable (N : LevyStochCalc.Poisson.PoissonRandomMeasure P ν)
  (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsPoissonFiltration N ℱ)

include hℱ in

theorem _root_.solution {φ : Ω → ℝ → E → ℝ}
    (hm : Measurable fun p : Ω × ℝ × E => φ p.1 p.2.1 p.2.2)
    (hp : Probability.MarkedProgressivelyMeasurable ℱ φ)
    (hq : ∀ T : ℝ, 0 < T → markedEnergy P ν T φ < ⊤) (c : ℝ)
    (hmc : Measurable fun p : Ω × ℝ × E => c * φ p.1 p.2.1 p.2.2)
    (hpc : Probability.MarkedProgressivelyMeasurable ℱ fun ω s e => c * φ ω s e)
    (hqc : ∀ T : ℝ, 0 < T → markedEnergy P ν T (fun ω s e => c * φ ω s e) < ⊤)
    {T : ℝ} (hT : 0 < T) :
    stochasticIntegral N ℱ hℱ (fun ω s e => c * φ ω s e) hmc hpc hqc T
      =ᵐ[P] fun ω => c * stochasticIntegral N ℱ hℱ φ hm hp hq T ω := by
  first
  | exact Prove2MeSourceProof.h_607da3f21f7f718eec49c956
  | apply Prove2MeSourceProof.h_607da3f21f7f718eec49c956 <;> assumption

