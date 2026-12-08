-- Prove2me | solution 1 for HirschMoveCore.npow_pow2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:22:22.651215+00:00
-- url     : https://prove2.me/submissions/f1d5da82-d09e-4b24-8680-ee037cfc9f22

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22
import Theorems.hex_80.hex_a1.Thm_HirschMoveCore_pow2_add

open HirschMoveCore

theorem solution (r k : Nat) : npow (pow2 r) k = pow2 (r * k) := by
  induction k with
  | zero => simp [npow, pow2]
  | succ k ih =>
    change pow2 r * npow (pow2 r) k = pow2 (r * (k + 1))
    rw [ih, Nat.mul_add, Nat.mul_one, Nat.add_comm, pow2_add]
