-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.kronKernel_shift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:33:54.757649+00:00
-- url     : https://prove2.me/submissions/de23268d-3458-4d88-93a4-1e83e74e5a24

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem spin_shift (k L j : Nat) (hj : j < L) : spinBit (k + 2 ^ L) j = spinBit k j := by
  unfold spinBit
  have h : (k + 2 ^ L) / 2 ^ j = k / 2 ^ j + 2 ^ (L - j) := by
    have : 2 ^ L = 2 ^ (L - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  have h2 : 2 ∣ 2 ^ (L - j) := Nat.dvd_of_pow_dvd (by omega) (Nat.dvd_refl _)
  rw [h]
  have : (k / 2 ^ j + 2 ^ (L - j)) % 2 = (k / 2 ^ j) % 2 := by omega
  rw [this]

theorem solution (a b : Int) (i k L : Nat) :
    kronKernel a b i (k + 2 ^ L) L = kronKernel a b i k L := by
  induction L generalizing k with
  | zero => simp [kronKernel]
  | succ n ih =>
    have h1 : k + 2 ^ (n+1) = (k + 2 ^ n) + 2 ^ n := by rw [Nat.pow_succ]; omega
    have e1 : kronKernel a b i (k + 2 ^ (n+1)) n = kronKernel a b i k n := by
      rw [h1, ih (k + 2 ^ n), ih k]
    have e2 : spinBit (k + 2 ^ (n+1)) n = spinBit k n := spin_shift k (n+1) n (by omega)
    show kronKernel a b i (k + 2 ^ (n+1)) n * _ = kronKernel a b i k n * _
    rw [e1, e2]
