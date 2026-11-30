-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_ae_zero
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:20:17.486573+00:00
-- url     : https://prove2.me/submissions/d9929f9a-a67f-409c-a9f3-d677e3df8254

import Definitions.hex_02.hex_4d.Def_SourceProof_2631a3786acbcf68272d1d52

import Definitions.hex_f0.hex_bf.Def_LevyStochCalc_Brownian_ItoL2CompletionMaster_F002
import Definitions.hex_46.hex_c2.Def_LevyStochCalc_Brownian_ItoZero_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The Itô integral of the zero integrand

The `L²`-isometry forces the Itô integral of the zero integrand to vanish almost surely, at
every time. This is what lets a coordinate of a vector Itô process carry no diffusion.

## Main statements

* `LevyStochCalc.Probability.progressivelyMeasurable_const` — a constant process is
  progressively measurable.
* `LevyStochCalc.Brownian.Ito.stochasticIntegralBrownian_ae_zero` — the Itô integral of the zero
  integrand vanishes almost surely.
-/

namespace LevyStochCalc

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

namespace Brownian.Ito

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (W : LevyStochCalc.Brownian.BrownianMotion P)
  (ℱ : Filtration ℝ ‹MeasurableSpace Ω›) (hℱ : IsBrownianFiltration W ℱ)

include hℱ in

theorem _root_.solution     (hm : Measurable (Function.uncurry fun (_ : Ω) (_ : ℝ) => (0 : ℝ)))
    (hp : Probability.ProgressivelyMeasurable ℱ fun (_ : Ω) (_ : ℝ) => (0 : ℝ))
    (hq : ∀ T, 0 < T → ∫⁻ _ω, ∫⁻ _s in Set.Icc (0 : ℝ) T,
      (‖(0 : ℝ)‖₊ : ℝ≥0∞) ^ 2 ∂volume ∂P < ⊤) (t : ℝ) :
    stochasticIntegralBrownian W ℱ hℱ (fun _ _ => (0 : ℝ)) hm hp hq t =ᵐ[P] 0 := by
  first
  | exact Prove2MeSourceProof.h_2631a3786acbcf68272d1d52
  | apply Prove2MeSourceProof.h_2631a3786acbcf68272d1d52 <;> assumption

