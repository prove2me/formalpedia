-- Prove2me | solution 2 for ForgottenOrderV2.tetrahedral_eigenvalue_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:33:25.188835+00:00
-- url     : https://prove2.me/submissions/b5c7d95c-4962-4d53-9674-381dbd9718b4

import Mathlib
import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem solution (m1 m2 m3 R : Int)
    (h12 : m2 ≤ m1) (h23 : m3 ≤ m2) (h30 : 0 ≤ m3) (hsum : m1 + m2 + m3 = 4 * R) :
    9 * m3 * (m1 + m2) ≤ 32 * R * R := by
  have h : m1 + m2 = 4 * R - m3 := by omega
  rw [h]
  nlinarith [sq_nonneg (m3 - R), mul_nonneg h30 (sub_nonneg.2 h23), mul_nonneg h30 (sub_nonneg.2 h12), sq_nonneg (m2 - m1), mul_nonneg (sub_nonneg.2 h23) (sub_nonneg.2 h12)]
