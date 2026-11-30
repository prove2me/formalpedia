-- Prove2me | solution 1 for MeasureTheory.IsPredictableTime.isStoppingTime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:01:51.78424+00:00
-- url     : https://prove2.me/submissions/1e313f08-8e06-4032-ace7-e621d51c48a5

import Definitions.hex_e3.hex_68.Def_SourceProof_80046f9678a88e61e0e9ed3e
import Definitions.hex_0f.hex_5a.Def_BrownianMotion_StochasticIntegral_PredictableTime_F000

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/


open ProbabilityTheory ENNReal Filter
open scoped Topology

open MeasureTheory

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}



variable [Preorder ι] {𝓕 : Filtration ι mΩ}

variable [OrderBot ι]


theorem solution (hτ : IsPredictableTime 𝓕 τ) :
    IsStoppingTime 𝓕 τ := by
  first
  | exact Prove2MeSourceProof.h_80046f9678a88e61e0e9ed3e
  | apply Prove2MeSourceProof.h_80046f9678a88e61e0e9ed3e <;> assumption
