-- Prove2me | solution 1 for ProbabilityTheory.IsKolmogorovProcess.tendstoInMeasure
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:25:21.98711+00:00
-- url     : https://prove2.me/submissions/89f25202-55fa-48c7-89fa-b436de599c14

import Definitions.hex_5b.hex_86.Def_SourceProof_e2b4da98e6a1a29ad7475503
import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.HolderNorm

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

theorem solution (hX : IsKolmogorovProcess X P p q M)
    (hq_pos : 0 < q) {T' : Set T} {u : ℕ → T'} {t : T}
    (hu : Tendsto (fun n ↦ (u n : T)) atTop (𝓝 t)) :
    TendstoInMeasure P (fun n ↦ X (u n)) atTop (X t) := by
  first
  | exact Prove2MeSourceProof.h_e2b4da98e6a1a29ad7475503
  | apply Prove2MeSourceProof.h_e2b4da98e6a1a29ad7475503 <;> assumption
