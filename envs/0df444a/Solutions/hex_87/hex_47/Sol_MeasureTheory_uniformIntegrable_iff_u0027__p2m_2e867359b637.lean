-- Prove2me | solution 1 for MeasureTheory.uniformIntegrable_iff_u0027__p2m_2e867359b637
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:20:10.780066+00:00
-- url     : https://prove2.me/submissions/ea54fae9-0384-43de-a17b-61691b04c584

import Definitions.hex_8a.hex_0b.Def_SourceProof_2e867359b6378d85438bc716
import Definitions.hex_8f.hex_74.Def_BrownianMotion_StochasticIntegral_UniformIntegrable_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Uniform integrability

-/

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory



variable {ι κ Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem solution [IsFiniteMeasure μ] [NormedAddCommGroup E] {X : κ → Ω → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    UniformIntegrable X p μ ↔
      (∀ i, AEStronglyMeasurable (X i) μ) ∧
        ∀ ε > 0, ∃ C : ℝ≥0, ∀ i, eLpNorm ({x | C < ‖X i x‖₊}.indicator (X i)) p μ ≤ ε := by
  first
  | exact Prove2MeSourceProof.h_2e867359b6378d85438bc716
  | apply Prove2MeSourceProof.h_2e867359b6378d85438bc716 <;> assumption
