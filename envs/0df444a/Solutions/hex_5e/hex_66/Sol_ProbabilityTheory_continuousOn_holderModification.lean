-- Prove2me | solution 1 for ProbabilityTheory.continuousOn_holderModification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T17:16:29.470703+00:00
-- url     : https://prove2.me/submissions/4e45aa09-f779-4bfd-af88-e87c67e071fb

import Definitions.hex_e2.hex_00.Def_SourceProof_666c1efb04864cf6da5c2a41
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
    (hX : IsKolmogorovProcess X P p q M) (hβ_pos : 0 < β) (ω : Ω) :
    ContinuousOn (fun t : T ↦ holderModification X β p U t ω) U := by
  first
  | exact Prove2MeSourceProof.h_666c1efb04864cf6da5c2a41
  | apply Prove2MeSourceProof.h_666c1efb04864cf6da5c2a41 <;> assumption
