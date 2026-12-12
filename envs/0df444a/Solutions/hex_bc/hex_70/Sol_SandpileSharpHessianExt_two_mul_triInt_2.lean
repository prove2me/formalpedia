-- Prove2me | solution 2 for SandpileSharpHessianExt.two_mul_triInt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:17:11.089213+00:00
-- url     : https://prove2.me/submissions/f25610fe-be8f-4729-a76f-c7bdd0be98be

import Definitions.hex_eb.hex_ee.Def_SandpileSharpHessianExt_9EFAGT
import Theorems.hex_b4.hex_45.Thm_SandpileSharpHessianExt_two_mul_tri

open SandpileSharpHessianExt

theorem solution (m : Int) : 2 * triInt m = m * (m - 1) := by
  cases m with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      change 2 * (tri k : Int) = ((k + 1 : Nat) : Int) * (((k + 1 : Nat) : Int) - 1)
      have hnat := two_mul_tri k
      have h1 : (((k + 1 : Nat) : Int) - 1) = (k : Int) := by omega
      rw [h1]
      have h2 : (2 : Int) * (tri k : Int) = ((2 * tri k : Nat) : Int) := by rfl
      have h3 : ((k + 1 : Nat) : Int) * (k : Int) = (((k + 1) * k : Nat) : Int) := by rfl
      rw [h2, h3, hnat, Nat.mul_comm]
  | negSucc k =>
    change 2 * (tri (k + 1) : Int) = (Int.negSucc k) * (Int.negSucc k - 1)
    have hnat := two_mul_tri (k + 1)
    have hns2 : Int.negSucc k - 1 = -((k + 2 : Nat) : Int) := by omega
    have hns1 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
    rw [hns2, hns1, Int.neg_mul_neg]
    have h2 : (2 : Int) * (tri (k + 1) : Int) = ((2 * tri (k + 1) : Nat) : Int) := by rfl
    have h3 : ((k + 1 : Nat) : Int) * ((k + 2 : Nat) : Int) = (((k + 1) * (k + 2) : Nat) : Int) := by rfl
    rw [h2, h3, hnat]
