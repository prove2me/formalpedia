-- Prove2me | solution 1 for AbelianRamsey.nat_div_eq_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:22:17.267983+00:00
-- url     : https://prove2.me/submissions/79c46b98-6e30-424a-bd7f-c5f791774313

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem solution (x d q : Nat) (hd : 0 < d)
    (hlo : q * d ≤ x) (hhi : x < (q + 1) * d) : x / d = q := by
  have h₁ : q ≤ x / d := (Nat.le_div_iff_mul_le hd).mpr hlo
  have h₂ : x / d < q + 1 := (Nat.div_lt_iff_lt_mul hd).mpr hhi
  omega
