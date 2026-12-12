-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_shift_head
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:46:40.696038+00:00
-- url     : https://prove2.me/submissions/765cc813-f2a2-4b4e-a26e-920b1d441e1d

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (f : Nat → Int) :
    ∀ m : Nat, sum1 f (m + 1) = f 1 + sum1 (fun k => f (k + 1)) m := by
  intro m
  induction m with
  | zero => simp [sum1]
  | succ n ih => rw [sum1, ih, sum1]; ring
