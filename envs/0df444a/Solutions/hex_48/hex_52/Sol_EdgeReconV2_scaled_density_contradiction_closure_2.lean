-- Prove2me | solution 2 for EdgeReconV2.scaled_density_contradiction_closure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:28:52.733082+00:00
-- url     : https://prove2.me/submissions/22a9304a-8757-4bf1-894c-1ad97b7f068c

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution (B m S1 E3 W : Nat)
    (hB : 3 ≤ B) (_hm : 1 ≤ m)
    (h1 : B * S1 < m) (h2 : B * E3 < m) (h3 : B * W < m) :
    B * (S1 + E3 + W) < 3 * m ∧ S1 + E3 + W < m := by
  have hsum : B * (S1 + E3 + W) < 3 * m := by
    rw [Nat.mul_add, Nat.mul_add]; omega
  have hBm : 3 * m ≤ B * m := Nat.mul_le_mul_right m hB
  have hlt : B * (S1 + E3 + W) < B * m := by omega
  have hstrict : S1 + E3 + W < m := by
    by_cases hc : S1 + E3 + W < m
    · exact hc
    · have hge : B * m ≤ B * (S1 + E3 + W) := Nat.mul_le_mul_left B (by omega)
      omega
  exact ⟨hsum, hstrict⟩
