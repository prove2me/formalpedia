-- Prove2me | solution 1 for ProbabilityTheory.measurable_edist_holderModification_u0027__p2m_7960d5c38b8e
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:45:53.212496+00:00
-- url     : https://prove2.me/submissions/e228072e-c1a5-4b1a-be6c-364d6800a109

import Definitions.hex_3e.hex_7b.Def_SourceProof_7960d5c38b8eae775e86c6b9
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

theorem solution {β₁ β₂ : ℝ≥0}
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < (q - d) / p)
    (hβ₂_pos : 0 < β₂) (hβ₂_lt : β₂ < (q - d) / p)
    (s t : T) :
    Measurable (fun ω ↦ edist (holderModification X β₁ p U s ω)
      (holderModification X β₂ p U t ω)) := by
  first
  | exact Prove2MeSourceProof.h_7960d5c38b8eae775e86c6b9
  | apply Prove2MeSourceProof.h_7960d5c38b8eae775e86c6b9 <;> assumption
