-- Prove2me | solution 1 for BinaryTrinomials.pow4_mod13_period6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:22:13.683942+00:00
-- url     : https://prove2.me/submissions/ab29e2de-9b13-4cc8-b494-5446daf0741f

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 6) % 13 = pow4 k % 13 := by
  have hp : ∀ k, pow4 k = 4 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ n ih => simp [pow4, ih, pow_succ]; ring
  rw [hp, hp, pow_add]; omega
