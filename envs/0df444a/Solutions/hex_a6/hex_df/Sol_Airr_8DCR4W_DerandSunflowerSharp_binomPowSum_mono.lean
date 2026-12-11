-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:06:10.37581+00:00
-- url     : https://prove2.me/submissions/a72ec811-15a8-4d6f-a56a-f80802858636

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (n x y : Nat) :
    ∀ k m : Nat, k ≤ m → binomPowSum n x y k ≤ binomPowSum n x y m := by
  intro k m h
  induction m with
  | zero =>
    have : k = 0 := by omega
    subst this; exact Nat.le_refl _
  | succ m ih =>
    by_cases hk : k = m + 1
    · subst hk; exact Nat.le_refl _
    · have := ih (by omega)
      exact Nat.le_trans this (by simp only [binomPowSum]; omega)
