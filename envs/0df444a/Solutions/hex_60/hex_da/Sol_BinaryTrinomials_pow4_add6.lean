-- Prove2me | solution 1 for BinaryTrinomials.pow4_add6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:21:20.970845+00:00
-- url     : https://prove2.me/submissions/c29445e9-7791-4b48-8813-9f2725a84145

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (k : Nat) : pow4 (k + 6) = 4096 * pow4 k := by
  have hp : ∀ k, pow4 k = 4 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ n ih => simp [pow4, ih, pow_succ]; ring
  rw [hp, hp]; ring
