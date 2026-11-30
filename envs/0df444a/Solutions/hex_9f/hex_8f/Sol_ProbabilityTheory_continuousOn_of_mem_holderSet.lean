-- Prove2me | solution 1 for ProbabilityTheory.continuousOn_of_mem_holderSet
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:31:03.809401+00:00
-- url     : https://prove2.me/submissions/6e70a09e-84e0-47f6-b937-f04f12262049

import Definitions.hex_6d.hex_6a.Def_SourceProof_8137cf74dab4ac62ba4f1c3c
import Definitions.hex_10.hex_4d.Def_BrownianMotion_Continuity_KolmogorovChentsov_F000_BM8fd8dc52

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

theorem solution (hT : HasCoveringExponent U c d)
    (hp_pos : 0 < p) (hβ_pos : 0 < β)
    {T' : Set T} {ω : Ω} (hω : ω ∈ holderSet X T' p β U) :
    ContinuousOn (fun (t : T') ↦ X t ω) {x : T' | ↑x ∈ U} := by
  exact Prove2MeSourceProof.h_8137cf74dab4ac62ba4f1c3c (p := p) (β := β) hT hp_pos hβ_pos hω
