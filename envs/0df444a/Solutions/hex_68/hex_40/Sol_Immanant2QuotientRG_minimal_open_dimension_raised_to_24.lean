-- Prove2me | solution 1 for Immanant2QuotientRG.minimal_open_dimension_raised_to_24
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:17:09.443929+00:00
-- url     : https://prove2.me/submissions/0c0b3b1e-96f7-47d9-b757-b70289fc63d9

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (s w : Nat) (hs : 4 ≤ s) (hw : 5 ≤ w)
    (hn : 23 ≤ s * (s + 1) / 2 + 2 * w) :
    24 ≤ s * (s + 1) / 2 + 2 * w := by
  -- Note: at s = 4, s*(s+1)/2 = 10 (even), so 10 + 2*w is ALWAYS even -> >= 23 implies >= 24!
  -- For s >= 5, s*(s+1)/2 >= 15, so 15 + 2*w >= 25 >= 24!
  by_cases h4 : s = 4
  · subst h4
    omega
  · have hs5 : 5 ≤ s := by omega
    have hmul : 30 ≤ s * (s + 1) := by
      have h1 : 5 * 6 ≤ s * (s + 1) := Nat.mul_le_mul hs5 (by omega)
      omega
    omega
