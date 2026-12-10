-- Prove2me | solution 1 for BinaryTrinomials.T09_seven_divides_M_3t_plus_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:24:26.273187+00:00
-- url     : https://prove2.me/submissions/72d1f896-1e0d-4ba2-96c1-93ea9c82ff99

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (t : Nat) : M_mod (3 * t + 1) % 7 = 0 := by
  have hp : ∀ k, pow4 k = 4 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ n ih => simp [pow4, ih, pow_succ]; ring
  simp only [M_mod, hp]; rw [pow_succ, pow_mul]; have : (4^3)^t % 7 = 1 := by rw [Nat.pow_mod]; norm_num
  omega
