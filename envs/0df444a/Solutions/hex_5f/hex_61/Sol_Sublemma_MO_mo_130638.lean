-- Prove2me | solution 1 for Sublemma.MO.mo_130638
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:39:33.893505+00:00
-- url     : https://prove2.me/submissions/fbab2a4a-e2fa-4c12-acbc-b49b3a081f48

import Mathlib
import Definitions.hex_30.hex_04.Def_Sublemma_Rem_mo_130638

set_option autoImplicit false

open Problem

open Problem

namespace Problem.Aux

lemma inv (β : ℝ) (hβ : 1 < β) : ∀ n : ℕ,
    0 < (agm β n).2 ∧ (agm β n).2 ≤ (agm β n).1 ∧
    (magm β n).1 - (magm β n).2.2 = 2 ^ n * (agm β n).1 ^ 2 ∧
    (magm β n).2.1 - (magm β n).2.2 = 2 ^ n * (agm β n).2 ^ 2 := by
  intro n
  induction n with
  | zero => simp [agm, magm]; linarith
  | succ n ih =>
    obtain ⟨hy, hxy, h1, h2⟩ := ih
    simp only [agm, magm]
    generalize (agm β n).1 = x at *
    generalize (agm β n).2 = y at *
    generalize (magm β n).1 = a at *
    generalize (magm β n).2.1 = b at *
    generalize (magm β n).2.2 = c at *
    have hx : 0 < x := lt_of_lt_of_le hy hxy
    have hs : Real.sqrt (x * y) ^ 2 = x * y := Real.sq_sqrt (by positivity)
    have hs0 : 0 < Real.sqrt (x * y) := Real.sqrt_pos.2 (by positivity)
    have hsq : Real.sqrt ((a - c) * (b - c)) = 2 ^ n * (x * y) := by
      rw [h1, h2]
      have : (2:ℝ) ^ n * x ^ 2 * (2 ^ n * y ^ 2) = (2 ^ n * (x * y)) ^ 2 := by ring
      rw [this]
      exact Real.sqrt_sq (by positivity)
    refine ⟨hs0, ?_, ?_, ?_⟩
    · exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x - y)]⟩
    · rw [hsq, pow_succ]; linear_combination (1/2) * h1 + (1/2) * h2
    · rw [hsq, pow_succ]; linear_combination (-(2:ℝ)^n * 2) * hs

end Problem.Aux

open Problem.Aux

theorem solution : ∀ β : ℝ, 1 < β → ∀ n : ℕ,
    (magm β n).1 = β ^ 2 - ∑ m ∈ Finset.range n, 2 ^ m * (((agm β m).1 ^ 2 - (agm β m).2 ^ 2) / 2) := by
  intro β hβ n
  induction n with
  | zero => simp [magm]
  | succ n ih =>
    obtain ⟨hy, hxy, h1, h2⟩ := inv β hβ n
    rw [Finset.sum_range_succ, ← sub_sub, ← ih]
    simp only [magm]
    nlinarith [h1, h2]
