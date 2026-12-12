-- Prove2me | solution 1 for EdgeReconV2.scaled_density_contradiction_closure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:26:23.88425+00:00
-- url     : https://prove2.me/submissions/50da0e21-6d04-4229-99be-c287c640eea3

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution (B m S1 E3 W : Nat)
    (hB : 3 ≤ B) (_hm : 1 ≤ m)
    (h1 : B * S1 < m) (h2 : B * E3 < m) (h3 : B * W < m) :
    B * (S1 + E3 + W) < 3 * m ∧ S1 + E3 + W < m := by
  have e : B * (S1 + E3 + W) = B * S1 + B * E3 + B * W := by rw [Nat.mul_add, Nat.mul_add]
  have h : B * (S1 + E3 + W) < 3 * m := by omega
  refine ⟨h, Nat.lt_of_not_ge ?_⟩
  intro hc'
  have h4 : B * m ≤ B * (S1 + E3 + W) := Nat.mul_le_mul_left B hc'
  have h5 : 3 * m ≤ B * m := Nat.mul_le_mul_right m hB
  omega
