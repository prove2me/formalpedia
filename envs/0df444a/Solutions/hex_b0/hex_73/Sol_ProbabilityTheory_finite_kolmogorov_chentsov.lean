-- Prove2me | solution 1 for ProbabilityTheory.finite_kolmogorov_chentsov
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-29T03:39:31.771488+00:00
-- url     : https://prove2.me/submissions/188a2d4b-d23a-4e3b-8444-628e3f639391

import Definitions.hex_5d.hex_ba.Def_SourceProof_ade94c0fef305d69001e8022

import Definitions.hex_8e.hex_b0.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F001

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

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem _root_.solution     (hT : HasBoundedCoveringNumber U c d)
    (hX : IsAEKolmogorovProcess X P p q M)
    (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ_pos : 0 < β) (T' : Set T) [hT' : Finite T'] (hT'U : T' ⊆ U) :
    ∫⁻ ω, ⨆ (s : T') (t : T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) ∂P
      ≤ M * constL T c d p q β U := by
  first
  | exact Prove2MeSourceProof.h_ade94c0fef305d69001e8022
  | apply Prove2MeSourceProof.h_ade94c0fef305d69001e8022 <;> assumption

