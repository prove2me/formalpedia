-- Prove2me | solution 1 for Set.FiniteExhaustion.subset
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:19:59.660861+00:00
-- url     : https://prove2.me/submissions/0bd464f1-e9a7-474b-a719-4faed831a885

import Definitions.hex_ad.hex_ac.Def_SourceProof_c04e339bb29872202a334605
import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Mathlib.Data.Set.FiniteExhaustion
open Set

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

theorem solution {α : Type*} {s : Set α} (K : FiniteExhaustion s) (n : ℕ) :
    K n ⊆ s := by
  first
  | exact Prove2MeSourceProof.h_c04e339bb29872202a334605
  | apply Prove2MeSourceProof.h_c04e339bb29872202a334605 <;> assumption
