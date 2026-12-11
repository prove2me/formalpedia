-- Prove2me | solution 1 for Width3Beyond3Tenths.thm42_bernstein_basis_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:27:28.566144+00:00
-- url     : https://prove2.me/submissions/d6b09be6-416e-479d-b4df-74b096eff935

import Definitions.hex_fe.hex_04.Def_Width3Beyond3Tenths_8TNSXG
import Mathlib.Tactic

open Width3Beyond3Tenths
theorem solution (S t : Int) (ht0 : 0 ≤ t) (htS : t ≤ S) (j k : Nat) :
    0 ≤ (t ^ j) * ((S - t) ^ k) := by
  have : 0 ≤ S - t := by linarith
  positivity
