-- Prove2me | solution 1 for LevyStochCalc.Brownian.Ito.perpItoIntegrals_combineBM
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:02:10.504828+00:00
-- url     : https://prove2.me/submissions/39cb13b4-954d-4089-a1af-72aa638f8dbf

import Definitions.hex_04.hex_96.Def_SourceProof_b23612bd7f724e39ce57d7eb

import Definitions.hex_8f.hex_4c.Def_LevyStochCalc_Brownian_ItoDriverLinear_F000
import Definitions.hex_12.hex_45.Def_LevyStochCalc_Brownian_ItoL2CompletionQuadVar_F000
import Definitions.hex_97.hex_bb.Def_LevyStochCalc_Brownian_PRPGrid_F001

/-
Copyright (c) 2026 Christian Garry. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Garry
-/

/-!
# One window of the multidimensional Brownian predictable representation

A weight orthogonal to every coordinate's Itô integrals is orthogonal to the integrals against
any unit linear combination of the coordinates, so the one-window statement transfers, and a
multidimensional cell character is a scalar character of the combination.
-/

namespace LevyStochCalc.Brownian.Ito

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

theorem _root_.solution (W : Multidim.MultidimBrownianMotion P d) {c : Fin d → ℝ}
    (hc : ∑ i, c i ^ 2 = 1) (ℱ : Filtration ℝ ‹MeasurableSpace Ω›)
    (hℱB : IsBrownianFiltration (Multidim.MultidimBrownianMotion.combineBM W hc) ℱ)
    (hℱi : ∀ i, IsBrownianFiltration (W.W i) ℱ)
    {Z : Ω → ℂ} (hZ2 : MemLp Z 2 P)
    (hperp : ∀ i, PerpItoIntegrals (W.W i) ℱ (hℱi i) Z) :
    PerpItoIntegrals (Multidim.MultidimBrownianMotion.combineBM W hc) ℱ hℱB Z := by
  first
  | exact Prove2MeSourceProof.h_b23612bd7f724e39ce57d7eb
  | apply Prove2MeSourceProof.h_b23612bd7f724e39ce57d7eb <;> assumption

