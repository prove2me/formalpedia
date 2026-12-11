-- Prove2me | solution 1 for SpecialFunctionMonotonicity.bernoulli_convex_power_induction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:59:54.446615+00:00
-- url     : https://prove2.me/submissions/1f0d226d-fd54-494a-b6bc-854d72d676bc

import Mathlib
import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
open SpecialFunctionMonotonicity

theorem solution (r : Int) (hr : 0 ≤ r) :
    ∀ k : Nat, 1 + (k : Int) * r ≤ (1 + r) ^ k ∧
      (0 < r → 2 ≤ k → 1 + (k : Int) * r < (1 + r) ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hp : 0 ≤ (1 + r) ^ n := pow_nonneg (by omega) n
    refine ⟨?_, ?_⟩
    · push_cast; rw [pow_succ]; nlinarith [mul_nonneg hr hr, mul_nonneg hr (sub_nonneg.2 h1)]
    · intro hr0 hn
      push_cast; rw [pow_succ]
      rcases Nat.lt_or_ge n 2 with h | h
      · have : n = 1 := by omega
        subst this; simp; nlinarith
      · have := h2 hr0 h
        nlinarith [mul_nonneg hr hr, mul_pos hr0 (sub_pos.2 this)]
