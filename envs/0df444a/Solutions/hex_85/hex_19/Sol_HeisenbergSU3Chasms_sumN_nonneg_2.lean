-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:01:13.381306+00:00
-- url     : https://prove2.me/submissions/29fad9c3-2559-4d3e-86c7-38ac41b2c8f9

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f : Nat → Rat) (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ sumN n f := by
  induction n with
  | zero => simp only [sumN]; grind
  | succ k ih =>
    simp only [sumN]
    have h1 : 0 ≤ sumN k f := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : 0 ≤ f k := h k (Nat.lt_succ_self k)
    grind
