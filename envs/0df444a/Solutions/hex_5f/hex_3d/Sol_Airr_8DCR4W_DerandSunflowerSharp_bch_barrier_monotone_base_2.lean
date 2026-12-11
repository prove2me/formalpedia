-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.bch_barrier_monotone_base
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:34:49.658593+00:00
-- url     : https://prove2.me/submissions/3f871770-c51c-4ae4-b081-e33d5c6c8a2e

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (A B : Nat) (hA : A ≥ 1) (hAB : A ≤ B) :
    (A - 1) * B ≤ A * (B - 1) := by
  have h1 : (A - 1) * B + B = A * B := by
    have h := Nat.add_mul (A - 1) 1 B
    rw [Nat.one_mul] at h
    have hA1 : A - 1 + 1 = A := by omega
    rw [hA1] at h; exact h.symm
  have h2 : A * (B - 1) + A = A * B := by
    have h := Nat.mul_add A (B - 1) 1
    rw [Nat.mul_one] at h
    have hB1 : B - 1 + 1 = B := by omega
    rw [hB1] at h; exact h.symm
  omega
