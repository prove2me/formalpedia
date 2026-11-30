-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.exists_predictable_horizonIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:16:47.668148+00:00
-- url     : https://prove2.me/submissions/66727e86-e3c0-4b91-b03c-a98b1956890f

import Definitions.hex_80.hex_98.Def_SourceProof_a18e40e475a8a5104c3fe504

import Definitions.hex_71.hex_9c.Def_LevyStochCalc_Brownian_PredictableIntegrand_F000

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# Admissible integrands have predictable versions

An admissible integrand agrees almost everywhere with a predictable process; cutting that process
to the horizon keeps it predictable and makes it admissible, and the two integrals agree almost
surely because the energy of their difference vanishes.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace LevyStochCalc.Brownian.Ito

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ ‹MeasurableSpace Ω›}

open LevyStochCalc.Probability

theorem _root_.solution (W : LevyStochCalc.Brownian.BrownianMotion P)
    (hℱ : IsBrownianFiltration W ℱ) (hℱ0 : ∀ t : ℝ, t ≤ 0 → ℱ 0 ≤ ℱ t) {T : ℝ} (hT : 0 < T)
    (G : HorizonIntegrand P ℱ T) :
    ∃ G' : HorizonIntegrand P ℱ T, Predictable ℱ G'.toFun ∧
      G'.integral W hℱ =ᵐ[P] G.integral W hℱ := by
  first
  | exact Prove2MeSourceProof.h_a18e40e475a8a5104c3fe504
  | apply Prove2MeSourceProof.h_a18e40e475a8a5104c3fe504 <;> assumption

