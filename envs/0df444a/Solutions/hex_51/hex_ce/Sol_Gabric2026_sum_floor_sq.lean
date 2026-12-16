-- Prove2me | solution 1 for Gabric2026.sum_floor_sq
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:06:06.585013+00:00
-- url     : https://prove2.me/submissions/33464a23-2ba8-47bb-b1c4-0c4b820fb4b7

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace Gabric2026

theorem inv_sq_sum (d : ℕ) (hd : 2 ≤ d) :
    ∑ j ∈ Finset.Icc 2 d, (1 : ℚ) / (j : ℚ) ^ 2 ≤ 3 / 4 - 1 / (d : ℚ) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ d hd ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hdpos : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
    have key : (1 : ℚ) / ((d : ℚ) + 1) ^ 2 ≤ 1 / d - 1 / ((d : ℚ) + 1) := by
      rw [div_sub_div _ _ (ne_of_gt hdpos) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast
    linarith

theorem sum_floor_sq_arch (d : ℕ) : 4 * ∑ j ∈ Finset.Icc 2 d, (d / j) ^ 2 ≤ 3 * d ^ 2 := by
  rcases Nat.lt_or_ge d 2 with hd | hd
  · rw [Finset.Icc_eq_empty (by omega)]
    simp
  · have h1 : ∀ j ∈ Finset.Icc 2 d,
        ((d / j : ℕ) : ℚ) ^ 2 ≤ (d : ℚ) ^ 2 * (1 / (j : ℚ) ^ 2) := by
      intro j hj
      have hj' : 2 ≤ j := (Finset.mem_Icc.1 hj).1
      have hj2 : (0 : ℚ) < j := by exact_mod_cast (by omega : 0 < j)
      have hm : ((d / j : ℕ) : ℚ) * j ≤ d := by exact_mod_cast Nat.div_mul_le_self d j
      have h0 : (0 : ℚ) ≤ ((d / j : ℕ) : ℚ) := by positivity
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have h3 : (((d / j : ℕ) : ℚ) * j) ^ 2 ≤ (d : ℚ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm 2
      nlinarith [h3]
    have h2 := Finset.sum_le_sum h1
    rw [← Finset.mul_sum] at h2
    have h3 := inv_sq_sum d hd
    have hd0 : (0 : ℚ) ≤ 1 / (d : ℚ) := by positivity
    have h3' : ∑ j ∈ Finset.Icc 2 d, (1 : ℚ) / (j : ℚ) ^ 2 ≤ 3 / 4 := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3' (sq_nonneg (d : ℚ))
    have : ((4 * ∑ j ∈ Finset.Icc 2 d, (d / j) ^ 2 : ℕ) : ℚ) ≤ ((3 * d ^ 2 : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast this

end Gabric2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Gabric2026 in
theorem solution (d : ℕ) : 4 * ∑ j ∈ Finset.Icc 2 d, (d / j) ^ 2 ≤ 3 * d ^ 2 := by
  apply Gabric2026.sum_floor_sq_arch <;> assumption
