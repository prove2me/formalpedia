-- Prove2me | solution 1 for MeasureTheory.upperCrossingTime_congr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:20:54.841858+00:00
-- url     : https://prove2.me/submissions/1fc4f5df-a4cd-46c6-840c-62b27262673e

import Definitions.hex_23.hex_d4.Def_SourceProof_20b2473f3f310cdd7e03094b
import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}


theorem solution
    (hIic : ∀ i ω, f i ω ≤ a ↔ g i ω ≤ a) (hIci : ∀ i ω, b ≤ f i ω ↔ b ≤ g i ω) (n : ℕ) :
    upperCrossingTime a b f N n = upperCrossingTime a b g N n := by
  first
  | exact Prove2MeSourceProof.h_20b2473f3f310cdd7e03094b
  | apply Prove2MeSourceProof.h_20b2473f3f310cdd7e03094b <;> assumption
