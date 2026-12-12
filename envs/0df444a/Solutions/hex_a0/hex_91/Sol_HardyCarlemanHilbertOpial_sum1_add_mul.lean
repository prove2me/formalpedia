-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.sum1_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T10:47:45.212478+00:00
-- url     : https://prove2.me/submissions/7729c05f-bd2f-4627-bf1a-f4f06e17ac6f

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution (u v w : Nat → Int) :
    ∀ N : Nat,
      sum1 (fun k => (u k + v k) * w k) N
        = sum1 (fun k => u k * w k) N + sum1 (fun k => v k * w k) N := by
  intro N
  induction N with
  | zero => simp [sum1]
  | succ n ih => simp only [sum1, ih]; ring
