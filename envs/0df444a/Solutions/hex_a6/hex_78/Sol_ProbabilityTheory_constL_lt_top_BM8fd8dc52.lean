-- Prove2me | solution 1 for ProbabilityTheory.constL_lt_top_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:30:59.436754+00:00
-- url     : https://prove2.me/submissions/52aadc52-4a8c-4558-9a80-5ee91a15057f

import Definitions.hex_eb.hex_8b.Def_SourceProof_ed1669131e7bfacd70789378_BM8fd8dc52
import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52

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



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem solution
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hp_pos : 0 < p) (hdq_lt : d < q) (hβ_lt : β < (q - d) / p) :
    constL c d p q β < ∞ := by
  first
  | exact Prove2MeSourceProof.h_ed1669131e7bfacd70789378
  | apply Prove2MeSourceProof.h_ed1669131e7bfacd70789378 <;> assumption
