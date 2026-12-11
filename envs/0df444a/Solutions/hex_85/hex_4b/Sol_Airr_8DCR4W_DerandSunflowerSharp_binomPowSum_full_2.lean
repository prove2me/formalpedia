-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_full
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:35:23.248869+00:00
-- url     : https://prove2.me/submissions/0137e635-b46e-4b84-bd28-8b2e4cf1be97

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_da.hex_6d.Thm_Airr_8DCR4W_DerandSunflowerSharp_binomPowSum_step
import Theorems.hex_25.hex_56.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_gt_zero
import Theorems.hex_04.hex_b1.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_zero_right

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (x y : Nat) :
    ∀ n : Nat, binomPowSum n x y n = (x + y) ^ n := by
  intro n
  induction n with
  | zero =>
    unfold binomPowSum
    rw [binom_zero_right, Nat.pow_zero, Nat.pow_zero, Nat.mul_one]
  | succ m ih =>
    rw [binomPowSum_step m x y m (Nat.le_refl m)]
    have hgt : binomPowSum m x y (m + 1) = binomPowSum m x y m := by
      change binomPowSum m x y m + binom m (m + 1) * x ^ (m + 1) * y ^ (m - (m + 1)) = _
      rw [binom_gt_zero m (m + 1) (by omega)]
      simp only [Nat.zero_mul, Nat.add_zero]
    rw [hgt, ih, ← Nat.add_mul, Nat.add_comm y x, Nat.pow_succ, Nat.mul_comm]
