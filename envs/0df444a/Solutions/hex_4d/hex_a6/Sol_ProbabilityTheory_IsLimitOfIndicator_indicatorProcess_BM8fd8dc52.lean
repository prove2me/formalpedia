-- Prove2me | solution 1 for ProbabilityTheory.IsLimitOfIndicator.indicatorProcess_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:25:19.842057+00:00
-- url     : https://prove2.me/submissions/7cce8435-4df0-4cfb-8c7e-fe7ced99c576

import Definitions.hex_1c.hex_a0.Def_SourceProof_11bb60daeeb4a4b137b43a03_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : T → Ω → E} {c : ℝ≥0∞}
  {U : Set T}

section IndicatorProcess

variable {A : Set Ω} [hE : Nonempty E]

end IndicatorProcess

variable [PseudoEMetricSpace E] [hE : Nonempty E]
  [TopologicalSpace T] [SecondCountableTopology T]

theorem solution {Y X : T → Ω → E}
    (hY : IsLimitOfIndicator Y X P U) (A : Set Ω) (hA_meas : MeasurableSet A)
    (hA_ae : ∀ᵐ ω ∂P, ω ∈ A) :
    IsLimitOfIndicator (fun t ↦ indicatorProcess Y A t) X P U := by
  first
  | exact Prove2MeSourceProof.h_11bb60daeeb4a4b137b43a03
  | apply Prove2MeSourceProof.h_11bb60daeeb4a4b137b43a03 <;> assumption
