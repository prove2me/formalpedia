-- Prove2me | solution 1 for OV80.binomSumTo_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:15:46.188228+00:00
-- url     : https://prove2.me/submissions/57316418-a1de-47e2-b005-dd2a689bf229

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_63.hex_e0.Thm_OV80_binomSumTo_succ
import Theorems.hex_8d.hex_b1.Thm_OV80_binom_gt_zero

open OV80

theorem solution (n : Nat) : binomSumTo n n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [binomSumTo_succ]
    have h1 : binomSumTo n (n + 1) = binomSumTo n n := by
      simp [binomSumTo, binom_gt_zero n (n + 1) (by omega)]
    rw [h1, ih, Nat.pow_succ]
    omega
