-- Prove2me | solution 1 for OV82.binom_pow2_sub_two_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:44:38.587614+00:00
-- url     : https://prove2.me/submissions/3d3d51ad-de1e-48e2-b016-d41e908f77d1

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM
import Theorems.hex_0c.hex_b6.Thm_OV82_binom_pow2_sub_one_odd

open OV82

theorem solution (a : Nat) (ha : a ≥ 1) :
    ∀ k, k ≤ 2 ^ a - 2 → binom (2 ^ a - 2) k % 2 = if k % 2 == 0 then 1 else 0 := by
  have hpow_ge2 : 2 ≤ 2 ^ a := by
    have : 2 ^ 1 ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
    omega
  intro k
  induction k with
  | zero =>
    intro _
    simp [binom]
  | succ k ih =>
    intro hk
    have hstep : 2 ^ a - 1 = (2 ^ a - 2) + 1 := by omega
    have hodd := binom_pow2_sub_one_odd a (k + 1) (by omega)
    rw [hstep] at hodd
    change (binom (2 ^ a - 2) k + binom (2 ^ a - 2) (k + 1)) % 2 = 1 at hodd
    have hprev := ih (by omega)
    have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hk2 with hk2 | hk2
    · have hk1 : (k + 1) % 2 = 1 := by omega
      simp only [hk2, hk1] at hprev ⊢
      simp at hprev ⊢; omega
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [hk2, hk1] at hprev ⊢
      simp at hprev ⊢; omega
