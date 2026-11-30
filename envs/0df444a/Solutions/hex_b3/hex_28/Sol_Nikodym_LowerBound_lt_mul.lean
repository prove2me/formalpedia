-- Prove2me | solution 1 for Nikodym.LowerBound.lt_mul
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-11-28T12:08:15.583078+00:00
-- url     : https://prove2.me/submissions/19471f82-eebf-4505-89fa-8aa30e403db3

import Mathlib.Data.Nat.Basic

theorem solution (a M L : ℕ) (hL : 0 < L) : a * M < (a * M / L + 1) * L := by
  have hx := Nat.div_add_mod (a * M) L
  have hr := Nat.mod_lt (a * M) hL
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a * M / L) L]
  omega
