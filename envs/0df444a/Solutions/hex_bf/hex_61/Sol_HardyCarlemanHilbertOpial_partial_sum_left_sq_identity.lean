-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.partial_sum_left_sq_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:52:23.897356+00:00
-- url     : https://prove2.me/submissions/a486f156-6c39-4aef-985a-f333255ff271

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
open HardyCarlemanHilbertOpial

theorem solution (g : Nat → Int) :
    ∀ N : Nat,
      2 * sum1 (fun k => sum1 g (k - 1) * g k) N = (sum1 g N) ^ 2 - sum1 (fun k => g k ^ 2) N := by
  intro N; induction N with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1, Nat.add_sub_cancel] at *
    nlinarith [ih]
