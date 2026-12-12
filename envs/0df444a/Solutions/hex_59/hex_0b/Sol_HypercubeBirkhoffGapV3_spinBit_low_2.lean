-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.spinBit_low
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:33:57.018363+00:00
-- url     : https://prove2.me/submissions/8579b73c-e600-4c99-9067-1381cbb5d47e

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (k j L : Nat) (hj : j < L) :
    spinBit (k + 2 ^ L) j = spinBit k j := by
  unfold spinBit
  have hdiv : 2 ^ L = 2 ^ j * 2 ^ (L - j) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hge1 : 1 ≤ L - j := by omega
  have heven : 2 ∣ 2 ^ (L - j) := by
    have : L - j = (L - j - 1) + 1 := by omega
    rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
  have hpow_pos : 0 < 2 ^ j := Nat.pow_pos (by omega)
  have hq : (k + 2 ^ L) / 2 ^ j = k / 2 ^ j + 2 ^ (L - j) := by
    rw [hdiv, Nat.mul_comm (2 ^ j), Nat.add_mul_div_right _ _ hpow_pos]
  rw [hq]
  rcases heven with ⟨t, ht⟩
  rw [ht]
  have hmod : (k / 2 ^ j + 2 * t) % 2 = (k / 2 ^ j) % 2 := by omega
  rw [hmod]
