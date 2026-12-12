-- Prove2me | solution 2 for FiniteFreeRootGaps.sturm_universal_failure_odd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:17:51.297965+00:00
-- url     : https://prove2.me/submissions/53b80600-4021-47f6-b9f1-f74879406029

import Definitions.hex_67.hex_2b.Def_FiniteFreeRootGapsCore_94PAR7

open FiniteFreeRootGaps

theorem solution (d : Nat) (hd : 5 ≤ d) :
    80000 * d * (2 * d + 1) < 98596 * 2 * (d * d - 1) := by
  have hd2 : 1 ≤ d * d := by
    have : 5 * 5 ≤ d * d := Nat.mul_le_mul hd hd
    omega
  have h1 : 105960 ≤ 37192 * d - 80000 := by omega
  have h2 : 5 * 105960 ≤ d * (37192 * d - 80000) := Nat.mul_le_mul hd h1
  have h3 : 80000 * d ≤ 37192 * (d * d) := by
    have : 80000 * d ≤ 37192 * d * d := by
      have ha : 80000 ≤ 37192 * d := by omega
      exact Nat.mul_le_mul_right d ha
    have hassoc : 37192 * d * d = 37192 * (d * d) := Nat.mul_assoc 37192 d d
    omega
  have h4 : d * (37192 * d - 80000) = 37192 * (d * d) - 80000 * d := by
    rw [Nat.mul_sub_left_distrib]
    have e1 : d * (37192 * d) = 37192 * (d * d) := by ac_rfl
    have e2 : d * 80000 = 80000 * d := Nat.mul_comm d 80000
    rw [e1, e2]
  have h5 : 197192 < 37192 * (d * d) - 80000 * d := by omega
  have hl : 80000 * d * (2 * d + 1) = 160000 * (d * d) + 80000 * d := by
    rw [Nat.mul_add, Nat.mul_one]
    have : 80000 * d * (2 * d) = (80000 * 2) * (d * d) := by ac_rfl
    rw [this]
  have hr : 98596 * 2 * (d * d - 1) = 197192 * (d * d) - 197192 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hl, hr]
  omega
