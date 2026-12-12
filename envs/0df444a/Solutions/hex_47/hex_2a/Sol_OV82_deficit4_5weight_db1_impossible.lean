-- Prove2me | solution 1 for OV82.deficit4_5weight_db1_impossible
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:42:47.572859+00:00
-- url     : https://prove2.me/submissions/b67cef91-4201-4dc4-8d1a-e2d5ff2f6f6f

import Definitions.hex_85.hex_0f.Def_OV82_VonZurGathenRoche_8GE8WM

open OV82

theorem solution (m da : Nat) (hm : m ≥ 3) :
    da * da * (m - 1) ≠ 2 * m := by
  intro heq
  by_cases h0 : da = 0
  · subst h0; simp at heq; omega
  · by_cases h1 : da = 1
    · subst h1; simp at heq; omega
    · have hda : da ≥ 2 := by omega
      have hsq : da * da ≥ 4 := Nat.mul_le_mul hda hda
      have hmul : 4 * (m - 1) ≤ da * da * (m - 1) := Nat.mul_le_mul_right (m - 1) hsq
      omega
