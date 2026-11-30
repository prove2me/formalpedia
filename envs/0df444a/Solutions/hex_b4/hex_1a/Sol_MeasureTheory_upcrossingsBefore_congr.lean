-- Prove2me | solution 1 for MeasureTheory.upcrossingsBefore_congr
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:20:54.999159+00:00
-- url     : https://prove2.me/submissions/dd49d006-827b-4b14-933e-adeb229976fe

import Definitions.hex_7a.hex_29.Def_SourceProof_7bb0a39b4c19cc02b3e84090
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
    (hIic : ∀ i ω, f i ω ≤ a ↔ g i ω ≤ a) (hIci : ∀ i ω, b ≤ f i ω ↔ b ≤ g i ω) :
    upcrossingsBefore a b f N ω = upcrossingsBefore a b g N ω := by
  first
  | exact Prove2MeSourceProof.h_7bb0a39b4c19cc02b3e84090
  | apply Prove2MeSourceProof.h_7bb0a39b4c19cc02b3e84090 <;> assumption
