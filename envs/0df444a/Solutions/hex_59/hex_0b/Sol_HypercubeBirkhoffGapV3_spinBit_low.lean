-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.spinBit_low
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:30:44.873053+00:00
-- url     : https://prove2.me/submissions/4df373a3-a484-45f0-9c2e-ff53166c29e5

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem solution (k j L : Nat) (hj : j < L) :
    spinBit (k + 2 ^ L) j = spinBit k j := by
  unfold spinBit
  have : (k + 2 ^ L) / 2 ^ j = k / 2 ^ j + 2 ^ (L - j) := by
    have : 2 ^ L = 2 ^ j * 2 ^ (L - j) := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
  rw [this]
  have : 2 ^ (L - j) % 2 = 0 := by
    obtain ⟨d, hd⟩ : ∃ d, L - j = d + 1 := ⟨L - j - 1, by omega⟩
    rw [hd, Nat.pow_succ]; simp
  simp [Nat.add_mod, this]
