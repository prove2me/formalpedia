-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.binom_le_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:01:20.586259+00:00
-- url     : https://prove2.me/submissions/35661231-7ce6-4add-a2c4-b89793eda0cf

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution : ∀ n k : Nat, binom n k ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => intro k; cases k with | zero => decide | succ _ => exact Nat.zero_le _
  | succ m ihm =>
    intro k
    cases k with
    | zero => unfold binom; exact Nat.one_le_pow _ _ (by omega)
    | succ j =>
      unfold binom
      have h1 := ihm j; have h2 := ihm (j + 1)
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      omega
