-- Prove2me | solution 1 for ProbabilityTheory.uniformContinuousOn_holderModification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:20:54.680445+00:00
-- url     : https://prove2.me/submissions/f40ac967-b586-4481-8703-3f275874fb78

import Definitions.hex_b5.hex_ce.Def_SourceProof_d3cfead58436f4959dbad7ff
import Definitions.hex_1f.hex_9e.Def_BrownianMotion_Continuity_KolmogorovChentsov_F001_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

omit [MeasurableSpace E] [BorelSpace E] in
theorem solution
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M) (hβ_pos : 0 < β)
    (ω : Ω) :
    UniformContinuousOn (fun t : T ↦ holderModification X β p U t ω) U := by
  first
  | exact Prove2MeSourceProof.h_d3cfead58436f4959dbad7ff
  | apply Prove2MeSourceProof.h_d3cfead58436f4959dbad7ff <;> assumption
