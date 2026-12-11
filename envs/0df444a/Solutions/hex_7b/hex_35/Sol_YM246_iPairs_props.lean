-- Prove2me | solution 1 for YM246.iPairs_props
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:42:05.084776+00:00
-- url     : https://prove2.me/submissions/c1a21762-c5cc-4146-a651-0949bec1766d

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem solution (k : Nat) :
    (iPairs k).length = 2 * k ∧
    sumRe2 (iPairs k) = 0 ∧
    sumIm2One (iPairs k) = 0 ∧
    sumIm2Sqrt3 (iPairs k) = 0 ∧
    sumAngle6 (iPairs k) % 12 = 0 := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hlen, hre, him1, him3, hang⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [iPairs, List.length]; omega
    · simp only [iPairs, sumRe2, re2]; omega
    · simp only [iPairs, sumIm2One, im2One]; omega
    · simp only [iPairs, sumIm2Sqrt3, im2Sqrt3]; omega
    · simp only [iPairs, sumAngle6, angle6]; omega
