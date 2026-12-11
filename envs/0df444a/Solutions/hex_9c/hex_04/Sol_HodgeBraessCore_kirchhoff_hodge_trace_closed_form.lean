-- Prove2me | solution 1 for HodgeBraessCore.kirchhoff_hodge_trace_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:57:53.824218+00:00
-- url     : https://prove2.me/submissions/2425a269-2ba4-4b44-b05d-6369cf9d4f8c

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (Q A B r k : Int) :
    (k * (Q - 1) * A - (A - 1)) +
    (Q * (B - 1) * A - (r - k) * (Q - 1) * A) +
    ((B * Q * A - 1) * (Q - 1)) =
    kirchhoffTraceCleared Q A B r k := by
  dsimp only [kirchhoffTraceCleared]
  have h1 : k * (Q - 1) * A - (r - k) * (Q - 1) * A = (2 * k - r) * (Q - 1) * A := by
    rw [Int.mul_assoc k (Q - 1) A, Int.mul_assoc (r - k) (Q - 1) A, Int.mul_assoc (2 * k - r) (Q - 1) A]
    generalize (Q - 1) * A = M
    simp only [Int.sub_mul]
    have a4 : 2 * k * M = 2 * (k * M) := Int.mul_assoc 2 k M
    rw [a4]
    omega
  have h2 : Q * (B - 1) * A + (B * Q * A - 1) * (Q - 1) - (A - 1)
      = (B * Q * Q - Q - 1) * A - (Q - 2) := by
    have e1 : Q * (B - 1) * A = Q * B * A - Q * A := by
      rw [Int.mul_sub, Int.mul_one, Int.sub_mul]
    have e2 : (B * Q * A - 1) * (Q - 1) = B * Q * A * Q - B * Q * A - Q + 1 := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
    have e3 : (B * Q * Q - Q - 1) * A = B * Q * Q * A - Q * A - A := by
      simp only [Int.sub_mul, Int.one_mul]
    have e4 : B * Q * A * Q = B * Q * Q * A := by
      rw [Int.mul_assoc (B * Q) A Q, Int.mul_comm A Q, ← Int.mul_assoc]
    have e5 : Q * B * A = B * Q * A := by rw [Int.mul_comm Q B]
    rw [e1, e2, e3, e4, e5]
    omega
  omega
