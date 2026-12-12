-- Prove2me | solution 1 for ForgottenOrderV2.tetrahedral_eigenvalue_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:33:24.453244+00:00
-- url     : https://prove2.me/submissions/ed055b96-8b10-4fa7-9b02-858d7ddbb0bf

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (m1 m2 m3 R : Int)
    (h12 : m2 ≤ m1) (h23 : m3 ≤ m2) (h30 : 0 ≤ m3) (hsum : m1 + m2 + m3 = 4 * R) :
    9 * m3 * (m1 + m2) ≤ 32 * R * R := by
  have hm3 : 3 * m3 ≤ 4 * R := by omega
  have hdiff : 0 ≤ 4 * R - 3 * m3 := by omega
  have hid : 32 * R * R - 9 * m3 * (m1 + m2) = (4 * R - 3 * m3) * (8 * R - 3 * m3) := by
    have : m1 + m2 = 4 * R - m3 := by omega
    rw [this]; grind
  have hpos : 0 ≤ 8 * R - 3 * m3 := by omega
  have hprod : 0 ≤ (4 * R - 3 * m3) * (8 * R - 3 * m3) := Int.mul_nonneg hdiff hpos
  omega
