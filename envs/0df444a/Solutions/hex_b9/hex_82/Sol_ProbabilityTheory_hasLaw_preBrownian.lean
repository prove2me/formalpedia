-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_preBrownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:37:11.761539+00:00
-- url     : https://prove2.me/submissions/22e48b7e-4cf6-4389-90db-e9f31960955a

import Definitions.hex_c3.hex_aa.Def_SourceProof_99f5f3b5e269b687b728863f
import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

theorem solution : HasLaw (fun ω ↦ (preBrownian · ω)) gaussianLimit gaussianLimit := by
  first
  | exact Prove2MeSourceProof.h_99f5f3b5e269b687b728863f
  | apply Prove2MeSourceProof.h_99f5f3b5e269b687b728863f <;> assumption
