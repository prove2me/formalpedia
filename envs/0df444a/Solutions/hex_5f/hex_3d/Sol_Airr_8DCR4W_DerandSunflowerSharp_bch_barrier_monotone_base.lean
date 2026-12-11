-- Prove2me | solution 1 for Airr_8DCR4W.DerandSunflowerSharp.bch_barrier_monotone_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:13:01.423497+00:00
-- url     : https://prove2.me/submissions/a331fd78-a5b8-48eb-8655-9e08594564c4

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (A B : Nat) (hA : A ≥ 1) (hAB : A ≤ B) :
    (A - 1) * B ≤ A * (B - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.mul_add, Nat.add_mul]
  have := Nat.mul_le_mul_left a (show a ≤ b by omega)
  omega
