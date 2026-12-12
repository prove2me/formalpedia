-- Prove2me | solution 1 for OV82.prime_dvd_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:41:55.073476+00:00
-- url     : https://prove2.me/submissions/67237519-7913-4cb4-a9fc-e83c7d93186e

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Lucas
import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  have : p.Prime := by
    rw [Nat.prime_def]
    exact ⟨hp.1, fun m hm => by rcases hp.2 m hm with h | h <;> simp [h]⟩
  exact (Nat.Prime.dvd_mul this).1 hdvd
