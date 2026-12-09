-- Prove2me | solution 1 for PolyReconfigCore.geometric_telescoping_and_root1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:30:03.408337+00:00
-- url     : https://prove2.me/submissions/8d90856b-f804-4a5b-9723-ba9b82b5f342

import Definitions.hex_cc.hex_32.Def_PolyReconfigCore_8W0SRK

open PolyReconfigCore

theorem solution (m : Nat) (x : Int) :
    (1 - x) * geomSum x m = 1 - ipow x m ∧ 1 - ipow 1 m = 0 := by
  constructor
  · induction m with
    | zero => unfold geomSum ipow; simp
    | succ m ih =>
      unfold geomSum
      rw [Int.mul_add, ih]
      have hstep : ipow x (m + 1) = x * ipow x m := rfl
      rw [hstep, Int.sub_mul, Int.one_mul]
      omega
  · induction m with
    | zero => rfl
    | succ m ih =>
      have hstep : ipow 1 (m + 1) = 1 * ipow 1 m := rfl
      rw [hstep, Int.one_mul]; exact ih
