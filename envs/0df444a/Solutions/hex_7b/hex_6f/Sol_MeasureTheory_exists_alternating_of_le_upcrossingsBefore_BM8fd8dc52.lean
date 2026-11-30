-- Prove2me | solution 1 for MeasureTheory.exists_alternating_of_le_upcrossingsBefore_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:11:34.285923+00:00
-- url     : https://prove2.me/submissions/8b799427-cf99-44b6-9f90-db061ab5a9c8

import Definitions.hex_ad.hex_c2.Def_SourceProof_17683012ceda8988fdc379c5
import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rohit Manokaran. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran
-/


open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω}
  {f g : ℕ → Ω → ℝ} {a b : ℝ} {N : ℕ} {ω : Ω}


theorem solution (hab : a < b) {m : ℕ}
    (hm : m ≤ upcrossingsBefore a b f N ω) :
    ∃ c : ℕ → ℕ, (∀ i, i + 1 < 2 * m → c i < c (i + 1)) ∧ (∀ i < 2 * m, c i < N)
      ∧ (∀ i < m, f (c (2 * i)) ω ≤ a) ∧ (∀ i < m, b ≤ f (c (2 * i + 1)) ω) := by
  first
  | exact Prove2MeSourceProof.h_17683012ceda8988fdc379c5
  | apply Prove2MeSourceProof.h_17683012ceda8988fdc379c5 <;> assumption
