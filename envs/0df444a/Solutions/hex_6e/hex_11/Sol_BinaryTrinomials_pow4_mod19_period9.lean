-- Prove2me | solution 1 for BinaryTrinomials.pow4_mod19_period9
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:22:39.870759+00:00
-- url     : https://prove2.me/submissions/8221ca6a-154c-4255-b39a-3824c498c49b

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 9) % 19 = pow4 k % 19 := by
  have hp : ∀ k, pow4 k = 4 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ n ih => simp [pow4, ih, pow_succ]; ring
  rw [hp, hp, pow_add]; omega
