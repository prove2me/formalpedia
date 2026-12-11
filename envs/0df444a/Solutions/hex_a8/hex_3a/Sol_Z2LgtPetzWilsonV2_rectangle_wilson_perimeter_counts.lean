-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.rectangle_wilson_perimeter_counts
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:22:52.412587+00:00
-- url     : https://prove2.me/submissions/2f7fefdc-82ae-4b04-bcbb-3ce11b8d5241

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (R T : Nat) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    rectPerimeterH R T = 2 * R ∧ rectPerimeterV R T = 2 * T := by
  unfold rectPerimeterH rectPerimeterV
  constructor
  · cases T with
    | zero => omega
    | succ t =>
      have hmul : 2 * R * (t + 1) = 2 * R * t + 2 * R := by
        rw [Nat.mul_add, Nat.mul_one]
      have hsub : t + 1 - 1 = t := by omega
      rw [hsub, hmul]
      omega
  · cases R with
    | zero => omega
    | succ r =>
      have hmul : 2 * (r + 1) * T = 2 * r * T + 2 * T := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub, hmul]
      omega
