-- Prove2me | solution 1 for LosslessCond.theorem_1_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:56:42.646578+00:00
-- url     : https://prove2.me/submissions/90cd826c-e469-4207-8ecd-93a556d7b7ad

import Mathlib
import Definitions.hex_06.hex_ba.Def_DetCCHard_commCost
import Theorems.hex_b4.hex_99.Thm_LosslessCond_theorem_5_5

set_option autoImplicit false

open LosslessCond in
theorem solution {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool) (c : ℕ)
    (hc : DetCCHard.Dcost M = c) (hc4 : 4 ≤ c) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ c - 1 ∧ ∃ (U : Finset X) (V : Finset Y),
      U.card = 2 ^ k ∧ V.card = 2 ^ k ∧
      (ε * c - 4) / 3 ≤ (k : ℝ) ∧
      (1 - ε) * ((k : ℝ) + 1) ≤ (DetCCHard.commCost M (U : Set X) (V : Set Y) : ℝ) := by
  obtain ⟨k, hk1, hkc, U, V, hU, hV, hcost, hmax⟩ := theorem_5_5 M c hc hc4 ε hε0 hε1
  exact ⟨k, hk1, hkc, U, V, hU, hV, le_trans (le_max_left _ _) hmax, hcost⟩
