-- Prove2me | solution 1 for TreeCoverHarmonicSharp.nat_sq_le_imp_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:08:48.960932+00:00
-- url     : https://prove2.me/submissions/6455241b-cde2-4438-9a03-154692251d79

import Definitions.hex_59.hex_58.Def_TreeCoverHarmonicSharp_8QCSM9

open TreeCoverHarmonicSharp

theorem solution (u v : Nat) (huv : u * u ≤ v * v) : u ≤ v := by
  by_cases h : u ≤ v
  · exact h
  · have hle : v + 1 ≤ u := by omega
    have hmul : (v + 1) * (v + 1) ≤ u * u := Nat.mul_le_mul hle hle
    have hstr : v * v < (v + 1) * (v + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
