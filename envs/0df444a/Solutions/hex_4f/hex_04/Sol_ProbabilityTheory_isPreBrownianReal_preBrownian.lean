-- Prove2me | solution 1 for ProbabilityTheory.isPreBrownianReal_preBrownian
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:40:34.477457+00:00
-- url     : https://prove2.me/submissions/acfafb70-0062-462a-9d18-0a8e015bb231

import Definitions.hex_ce.hex_c4.Def_SourceProof_ec15ca98ca31b58b2f1479da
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

theorem solution : IsPreBrownianReal preBrownian gaussianLimit := by
  first
  | exact Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da
  | apply Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da <;> assumption
