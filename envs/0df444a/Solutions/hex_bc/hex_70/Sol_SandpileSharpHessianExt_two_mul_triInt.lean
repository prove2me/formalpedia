-- Prove2me | solution 1 for SandpileSharpHessianExt.two_mul_triInt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:21:17.677906+00:00
-- url     : https://prove2.me/submissions/8b0a0cdc-4bb6-48ee-9feb-e3dd9145cbbc

import Mathlib
import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT

open SandpileSharpHessianExt

theorem solution (m : Int) : 2 * triInt m = m * (m - 1) := by
  have h : ∀ k : Nat, 2 * (tri k : Int) = k * (k + 1) := by
    intro k
    induction k with
    | zero => simp [tri]
    | succ k ih => simp only [tri]; push_cast; nlinarith [ih]
  unfold triInt
  match m with
  | Int.ofNat 0 => simp
  | Int.ofNat (k+1) => have := h k; simp only [Int.ofNat_eq_natCast]; push_cast; nlinarith [this]
  | Int.negSucc k => have := h (k+1); push_cast at *; rw [Int.negSucc_eq]; nlinarith [this]
