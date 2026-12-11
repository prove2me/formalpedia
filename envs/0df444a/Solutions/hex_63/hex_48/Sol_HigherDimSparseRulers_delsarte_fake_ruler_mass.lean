-- Prove2me | solution 1 for HigherDimSparseRulers.delsarte_fake_ruler_mass
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:44:03.584144+00:00
-- url     : https://prove2.me/submissions/d7399907-b940-4251-a8ea-f9ca02caa95e

import Definitions.hex_ac.hex_59.Def_HigherDimSparseRulers_9NQRY9

set_option maxRecDepth 200000
set_option maxHeartbeats 800000
open HigherDimSparseRulers

theorem solution (d K0_num Q : Nat) (hd : 1 ≤ d) (hK : 2 * Q ≤ K0_num) :
    2 ^ (d - 1) * (K0_num - 2 * Q) + 2 ^ d * Q = 2 ^ (d - 1) * K0_num := by
  cases d with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, Nat.pow_succ]
    have hmul : 2 ^ k * 2 * Q = 2 ^ k * (2 * Q) := Nat.mul_assoc (2 ^ k) 2 Q
    rw [hmul, ← Nat.mul_add, Nat.sub_add_cancel hK]
