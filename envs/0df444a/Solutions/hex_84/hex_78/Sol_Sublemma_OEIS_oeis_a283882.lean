-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a283882
-- status  : ACCEPTED   (disprove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:59:01.548562+00:00
-- url     : https://prove2.me/submissions/cba54301-2862-44ec-9499-e1612fec8ae5

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Convert
import Definitions.hex_40.hex_53.Def_Sublemma_Defs_oeis_a283882

set_option autoImplicit false

open Sublemma.Defs.oeis_a283882
open Problem

private theorem aux_nonneg (f : ℕ) (m : ℤ) : 0 ≤ Problem.aux f m := by
  induction f generalizing m with
  | zero => simp [Problem.aux]
  | succ f ih =>
    rw [Problem.aux]
    split
    · simp
    · exact add_nonneg (ih _) (ih _)

theorem solution : ¬ ((∀ n : ℕ,
      (35 ≤ 5 * n → 5 * n ≤ 72 → a (5 * n) = 138 * (n : ℤ) - 759) ∧
      (35 ≤ 5 * n + 1 → 5 * n + 1 ≤ 72 → a (5 * n + 1) = 5) ∧
      (35 ≤ 5 * n + 2 → 5 * n + 2 ≤ 72 → a (5 * n + 2) = 138) ∧
      (35 ≤ 5 * n + 3 → 5 * n + 3 ≤ 72 → a (5 * n + 3) = 3) ∧
      (35 ≤ 5 * n + 4 → 5 * n + 4 ≤ 72 → a (5 * n + 4) = 5)) ∧
    (∀ n : ℕ,
      (78 ≤ 5 * n → 5 * n ≤ 1245 → a (5 * n) = 1311) ∧
      (78 ≤ 5 * n + 1 → 5 * n + 1 ≤ 1245 → a (5 * n + 1) = 3) ∧
      (78 ≤ 5 * n + 2 → 5 * n + 2 ≤ 1245 → a (5 * n + 2) = 5) ∧
      (78 ≤ 5 * n + 3 → 5 * n + 3 ≤ 1245 → a (5 * n + 3) = 1311 * (n : ℤ) - 17181) ∧
      (78 ≤ 5 * n + 4 → 5 * n + 4 ≤ 1245 → a (5 * n + 4) = 5)) ∧
    (∀ n : ℕ,
      (1251 ≤ 5 * n → 5 * n ≤ 309192 → a (5 * n) = 5) ∧
      (1251 ≤ 5 * n + 1 → 5 * n + 1 ≤ 309192 →
        a (5 * n + 1) = 19047817435 * (n : ℤ) - 1178393232110703) ∧
      (1251 ≤ 5 * n + 2 → 5 * n + 2 ≤ 309192 → a (5 * n + 2) = 5) ∧
      (1251 ≤ 5 * n + 3 → 5 * n + 3 ≤ 309192 → a (5 * n + 3) = 19047817435) ∧
      (1251 ≤ 5 * n + 4 → 5 * n + 4 ≤ 309192 → a (5 * n + 4) = 3)) ∧
    (∀ n : ℕ,
      (309336 ≤ 5 * n → 5 * n ≤ 19047817368 → a (5 * n) = 5) ∧
      (309336 ≤ 5 * n + 1 → 5 * n + 1 ≤ 19047817368 →
        a (5 * n + 1) = 309258 * (n : ℤ) - 76697295) ∧
      (309336 ≤ 5 * n + 2 → 5 * n + 2 ≤ 19047817368 → a (5 * n + 2) = 5) ∧
      (309336 ≤ 5 * n + 3 → 5 * n + 3 ≤ 19047817368 → a (5 * n + 3) = 309258) ∧
      (309336 ≤ 5 * n + 4 → 5 * n + 4 ≤ 19047817368 → a (5 * n + 4) = 3))) := by
  intro h
  have q := (h.2.2.1 250).2.1 (by norm_num) (by norm_num)
  have qneg : Problem.a (5 * 250 + 1) = (-1173631277751953 : ℤ) := by
    convert q using 1 <;> norm_num
  have hn : 0 ≤ Problem.a (5 * 250 + 1) := aux_nonneg _ _
  omega
