-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.binomPowSum_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:35:39.861158+00:00
-- url     : https://prove2.me/submissions/70b84f4d-23ec-4513-b4c7-4e60ab46be6f

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (n x y : Nat) :
    ∀ k m : Nat, k ≤ m → binomPowSum n x y k ≤ binomPowSum n x y m := by
  intro k m hkm
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; exact Nat.le_refl _
  | succ j ih =>
    cases Nat.eq_or_lt_of_le hkm with
    | inl heq => subst heq; exact Nat.le_refl _
    | inr hlt =>
      have h1 := ih (by omega)
      change binomPowSum n x y k ≤ binomPowSum n x y j + binom n (j + 1) * x ^ (j + 1) * y ^ (n - (j + 1))
      omega
