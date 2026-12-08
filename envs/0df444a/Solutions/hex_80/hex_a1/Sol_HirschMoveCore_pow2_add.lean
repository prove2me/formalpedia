-- Prove2me | solution 1 for HirschMoveCore.pow2_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:22:05.781962+00:00
-- url     : https://prove2.me/submissions/64c4dbd9-0b72-4a77-8c14-16ee5f84e428

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem solution (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by
  induction a with
  | zero => simp [pow2]
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    change 2 * pow2 (a + b) = (2 * pow2 a) * pow2 b
    rw [ih, Nat.mul_assoc]
