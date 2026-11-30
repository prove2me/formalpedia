-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.HorizonIntegrand.integral_mean_zero
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:18:20.034044+00:00
-- url     : https://prove2.me/submissions/82c85af3-97af-4d0c-ac38-ca6f11b59df8

import Definitions.hex_14.hex_8d.Def_SourceProof_9af27f0e9a5c51338bfc8fcb

import Definitions.hex_86.hex_eb.Def_LevyStochCalc_Brownian_ItoL2CompletionApi_F002
import Definitions.hex_94.hex_66.Def_LevyStochCalc_Brownian_ItoRange_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# The range of the Itô integral on a horizon

An integrand supported in `[0, T]`, jointly and progressively measurable and of finite energy,
is admissible for the Itô integral up to `T`. Such integrands are closed under sums and scalar
multiples, and the integral is additive and homogeneous on them, so their integrals form a
submodule of `L²`. The isometry of differences carries an energy-Cauchy sequence of integrands to
an `L²`-Cauchy sequence of integrals, so that submodule is closed.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

section Energy

variable {T : ℝ}

end Energy

namespace HorizonIntegrand

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}

section Integral

variable {ℱ : Filtration ℝ ‹MeasurableSpace Ω›} {T : ℝ}
  (W : LevyStochCalc.Brownian.BrownianMotion P) (hℱ : IsBrownianFiltration W ℱ)

theorem _root_.solution (hT : 0 ≤ T) (G : HorizonIntegrand P ℱ T) :
    ∫ ω, G.integral W hℱ ω ∂P = 0 := by
  first
  | exact Prove2MeSourceProof.h_9af27f0e9a5c51338bfc8fcb
  | apply Prove2MeSourceProof.h_9af27f0e9a5c51338bfc8fcb <;> assumption

