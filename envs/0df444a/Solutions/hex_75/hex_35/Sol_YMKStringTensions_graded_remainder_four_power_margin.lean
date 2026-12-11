-- Prove2me | solution 1 for YMKStringTensions.graded_remainder_four_power_margin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:05:22.513799+00:00
-- url     : https://prove2.me/submissions/6aa69f84-6da4-4fd5-9982-d943a9286dd5

import Definitions.hex_de.hex_28.Def_KStringTensionCerts_8TBS0C

open YMKStringTensions

theorem solution (k q0 diff : Nat)
    (hq : 1 <= q0) (htri : k <= diff + q0) :
    k + 4 <= diff + 5 * q0 := by
  have h4 : 4 <= 4 * q0 := by
    have h := Nat.mul_le_mul_left 4 hq
    rw [Nat.mul_one] at h
    exact h
  have hsum : k + 4 <= (diff + q0) + 4 * q0 := Nat.add_le_add htri h4
  have h5q : q0 + 4 * q0 = 5 * q0 := by
    rw [Nat.add_comm]
    exact (Nat.succ_mul 4 q0).symm
  rw [Nat.add_assoc, h5q] at hsum
  exact hsum
