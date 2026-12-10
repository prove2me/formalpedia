-- Prove2me | solution 1 for BinaryTrinomials.T06_degree_mod_eight_eq_six
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:23:33.084921+00:00
-- url     : https://prove2.me/submissions/6c618894-e98f-4458-8817-ea3214623424

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.Defs
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials

theorem solution (k : Nat) (hk : 2 ≤ k) : m_deg k % 8 = 6 := by
  have hp : ∀ k, pow4 k = 4 ^ k := by
    intro k; induction k with
    | zero => rfl
    | succ n ih => simp [pow4, ih, pow_succ]; ring
  have h3 : 4 ^ (k-2) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
  have : 4 ^ k = 16 * 4 ^ (k-2) := by rw [← Nat.sub_add_cancel hk, pow_add]; simp; ring
  simp only [m_deg, hp]; omega
