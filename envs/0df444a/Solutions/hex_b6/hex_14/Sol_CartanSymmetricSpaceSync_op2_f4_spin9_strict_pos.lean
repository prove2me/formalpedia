-- Prove2me | solution 1 for CartanSymmetricSpaceSync.op2_f4_spin9_strict_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:39:41.17894+00:00
-- url     : https://prove2.me/submissions/dcac075b-e909-482b-8eaa-dc7f52884323

import Theorems.hex_10.hex_a3.Thm_CartanSymmetricSpaceSync_hurwitz_projective_identity

open CartanSymmetricSpaceSync

theorem solution (u s2 : Int) (hu : 0 ≤ u) (hs2 : 0 < s2) :
    0 < 32 * (s2 * s2) + 24 * (s2 * (u - s2)) := by
  have hEq : 32 * (s2 * s2) + 24 * (s2 * (u - s2)) = 24 * (u * s2) + 8 * (s2 * s2) := by
    have h := hurwitz_projective_identity 8 u s2
    simpa using h
  rw [hEq]
  have h1 : 0 ≤ 24 * (u * s2) := Int.mul_nonneg (by decide) (Int.mul_nonneg hu (Int.le_of_lt hs2))
  have h2 : 0 < 8 * (s2 * s2) := Int.mul_pos (by decide) (Int.mul_pos hs2 hs2)
  omega
