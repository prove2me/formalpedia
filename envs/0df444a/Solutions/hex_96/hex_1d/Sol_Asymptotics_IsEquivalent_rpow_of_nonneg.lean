-- Prove2me | solution 1 for Asymptotics.IsEquivalent.rpow_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:36:21.332867+00:00
-- url     : https://prove2.me/submissions/a7cb1033-56e3-481e-90ce-7453e647fa01

import Definitions.hex_e2.hex_a9.Def_SourceProof_0a011b0f5577644e90099faf
import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Mathlib.Data.Set.FiniteExhaustion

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

theorem solution {α : Type*}
    {t u : α → ℝ} (hu : 0 ≤ u) {l : Filter α} (h : t ~[l] u) {r : ℝ} :
    t ^ r ~[l] u ^ r := by
  first
  | exact Prove2MeSourceProof.h_0a011b0f5577644e90099faf
  | apply Prove2MeSourceProof.h_0a011b0f5577644e90099faf <;> assumption
