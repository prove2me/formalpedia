-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.rising_variation_domination
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:10:33.039038+00:00
-- url     : https://prove2.me/submissions/0283e7fc-f73a-4018-8931-91ea58009223

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial 
theorem solution (y : Nat → Int) (hy0 : y 0 = 0) :
    ∀ N : Nat,
      sum1 (fun k => (y (k - 1) + y k) * posInc y k) N ≤ (sum1 (posInc y) N) ^ 2 := by
  have hp : ∀ k, 0 ≤ posInc y k := by
    intro k; unfold posInc; split_ifs with h <;> omega
  have hd : ∀ k, 1 ≤ k → y k - y (k-1) = posInc y k - negInc y k := by
    intro k _; unfold posInc negInc; split_ifs <;> omega
  have hn : ∀ k, 0 ≤ negInc y k := by
    intro k; unfold negInc; split_ifs with h <;> omega
  have hyP : ∀ N, y N ≤ sum1 (posInc y) N := by
    intro N
    induction N with
    | zero => simp [sum1, hy0]
    | succ n ih =>
      have := hd (n+1) (by omega)
      have := hn (n+1)
      simp only [sum1, Nat.add_sub_cancel] at *
      omega
  intro N
  induction N with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1, Nat.add_sub_cancel]
    have h1 := hyP n
    have h2 := hyP (n+1)
    have h3 := hp (n+1)
    simp only [sum1] at h2
    set P := sum1 (posInc y) n
    set p := posInc y (n+1)
    nlinarith [mul_le_mul_of_nonneg_right (show y n + y (n+1) ≤ P + (P + p) by omega) h3]
