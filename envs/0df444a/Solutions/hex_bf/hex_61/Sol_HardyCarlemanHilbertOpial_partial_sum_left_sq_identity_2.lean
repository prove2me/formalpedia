-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.partial_sum_left_sq_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T12:00:08.537995+00:00
-- url     : https://prove2.me/submissions/d0bda364-da12-4476-b679-a11da0bbeea8

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (g : Nat → Int) :
    ∀ N : Nat,
      2 * sum1 (fun k => sum1 g (k - 1) * g k) N = (sum1 g N) ^ 2 - sum1 (fun k => g k ^ 2) N := by
  intro N
  induction N with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1, Nat.add_sub_cancel] at *
    grind
