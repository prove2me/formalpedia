-- Prove2me | solution 1 for MacWilliamsChi2Coding.choose_two_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:34:57.046078+00:00
-- url     : https://prove2.me/submissions/f323be18-8499-4c45-889d-b5f94ed10dd8

import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W
import Theorems.hex_3a.hex_c2.Thm_MacWilliamsChi2Coding_choose_one_right

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q

theorem solution (n : Nat) : 2 * choose n 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [choose, choose_one_right]
    cases m with
    | zero => rfl
    | succ k =>
      have h1 : 2 * (k + 1 + choose (k + 1) 2) = 2 * (k + 1) + 2 * choose (k + 1) 2 := by omega
      rw [h1, ih]
      have h2 : (k + 1) * (k + 1 - 1) = (k + 1) * k := by simp
      have h3 : (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 2) * (k + 1) := by simp
      rw [h2, h3]
      have h4 : (k + 2) * (k + 1) = k * (k + 1) + 2 * (k + 1) := Nat.add_mul k 2 (k + 1)
      have h5 : (k + 1) * k = k * (k + 1) := Nat.mul_comm _ _
      omega
