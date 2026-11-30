-- Prove2me | solution 1 for UniformContinuousOn.exists_tendsto_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:52:34.075052+00:00
-- url     : https://prove2.me/submissions/293698d7-b26d-49e8-9a3d-df2a57004dfe

import Definitions.hex_e5.hex_48.Def_SourceProof_62dfde857e76a0eeed3ee854_BM8fd8dc52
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

theorem solution {α β : Type*} [UniformSpace α] [FirstCountableTopology α]
    [UniformSpace β] [CompleteSpace β] {s t : Set α} (hs : Dense s) (ht : IsOpen t)
    {f : s → β} (hf : UniformContinuousOn f {x | ↑x ∈ t}) (a : α) (ha : a ∈ t) :
    ∃ c, Tendsto f (comap Subtype.val (𝓝 a)) (𝓝 c) := by
  first
  | exact Prove2MeSourceProof.h_62dfde857e76a0eeed3ee854
  | apply Prove2MeSourceProof.h_62dfde857e76a0eeed3ee854 <;> assumption
