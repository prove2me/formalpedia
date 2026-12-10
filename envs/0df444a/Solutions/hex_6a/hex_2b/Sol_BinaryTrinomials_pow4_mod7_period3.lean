-- Prove2me | solution 1 for BinaryTrinomials.pow4_mod7_period3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:21:47.428714+00:00
-- url     : https://prove2.me/submissions/b79b9db9-f0e6-4351-8a8a-1d99a77574fe

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 3) % 7 = pow4 k % 7 := by
  have hp : ∀ k, pow4 k = 4 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ n ih => simp [pow4, ih, pow_succ]; ring
  rw [hp, hp, pow_add]; omega
