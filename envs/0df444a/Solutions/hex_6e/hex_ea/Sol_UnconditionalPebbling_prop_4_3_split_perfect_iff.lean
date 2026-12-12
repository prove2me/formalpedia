-- Prove2me | solution 1 for UnconditionalPebbling.prop_4_3_split_perfect_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:02:57.803632+00:00
-- url     : https://prove2.me/submissions/c25cabcb-7e81-4d83-81a2-54201f0bb06b

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution (a b : Nat) :
    Nat.max (a + b + 1) (3 * b + 1) = a + b + 1 ↔ 2 * b ≤ a := by
  constructor
  · intro h; by_cases hle : a + b + 1 ≤ 3 * b + 1 <;> simp [Nat.max_def, hle] at h <;> omega
  · intro h; by_cases hle : a + b + 1 ≤ 3 * b + 1 <;> simp [Nat.max_def, hle] <;> omega
