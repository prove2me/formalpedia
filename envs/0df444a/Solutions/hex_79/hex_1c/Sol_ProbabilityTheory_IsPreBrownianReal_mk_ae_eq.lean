-- Prove2me | solution 1 for ProbabilityTheory.IsPreBrownianReal.mk_ae_eq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:26:35.088786+00:00
-- url     : https://prove2.me/submissions/5eac53da-7151-41bf-8f26-116fe4381e94

import Definitions.hex_25.hex_f0.Def_SourceProof_3c4eb3425f47951d2028e25e
import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52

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


variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

theorem solution (h : IsPreBrownianReal X P) (t : ℝ≥0) :
    h.mk X t =ᵐ[P] X t := by
  first
  | exact Prove2MeSourceProof.h_3c4eb3425f47951d2028e25e
  | apply Prove2MeSourceProof.h_3c4eb3425f47951d2028e25e <;> assumption
