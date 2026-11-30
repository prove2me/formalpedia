-- Prove2me | solution 1 for ProbabilityTheory.edist_modification_holderModification
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:36:20.911284+00:00
-- url     : https://prove2.me/submissions/fdb11d51-3def-4412-a795-1b2b97d1e50f

import Definitions.hex_b9.hex_18.Def_SourceProof_ceef003ef78e7468e29c22f2

import Definitions.hex_cd.hex_53.Def_BrownianMotion_Continuity_KolmogorovChentsov_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

theorem _root_.solution (hT : HasBoundedCoveringNumber U c d)
    [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    (t : T) (htU : t ∈ U) :
    ∀ᵐ ω ∂P, edist (holderModification X β p U t ω) (X t ω) = 0 := by
  first
  | exact Prove2MeSourceProof.h_ceef003ef78e7468e29c22f2
  | apply Prove2MeSourceProof.h_ceef003ef78e7468e29c22f2 <;> assumption

