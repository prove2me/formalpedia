-- Prove2me | solution 1 for ProbabilityTheory.measurable_holderModification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:45:50.858619+00:00
-- url     : https://prove2.me/submissions/55f25939-8e78-438c-801f-f2a534a48e78

import Definitions.hex_a4.hex_75.Def_SourceProof_ce03a67f7e0aea1cdf20c74d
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

theorem solution (hT : HasCoveringExponent U c d)
    [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    (t : T) :
    Measurable (holderModification X β p U t) := by
  first
  | exact Prove2MeSourceProof.h_ce03a67f7e0aea1cdf20c74d
  | apply Prove2MeSourceProof.h_ce03a67f7e0aea1cdf20c74d <;> assumption
