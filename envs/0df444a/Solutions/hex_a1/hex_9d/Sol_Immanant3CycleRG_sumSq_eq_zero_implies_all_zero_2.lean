-- Prove2me | solution 2 for Immanant3CycleRG.sumSq_eq_zero_implies_all_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:00:41.376289+00:00
-- url     : https://prove2.me/submissions/3beeea7a-bec8-4a50-a690-49e7df3c69b3

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5
import Theorems.hex_5d.hex_5d.Thm_Immanant3CycleRG_sumSq_nonneg

open Immanant3CycleRG

theorem solution (xs : List Int) (h : sumSq xs = 0) :
    ∀ x ∈ xs, x = 0 := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a as ih =>
    unfold sumSq at h
    have has : 0 ≤ sumSq as := sumSq_nonneg as
    have ha_sq : 0 ≤ a * a := by
      cases a with
      | ofNat n => exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
      | negSucc n =>
        have h1 : (Int.negSucc n) * (Int.negSucc n) = Int.ofNat ((n + 1) * (n + 1)) := by
          simp [Int.negSucc_mul_negSucc]
        rw [h1]
        exact Int.natCast_nonneg _
    have ha0 : a * a = 0 := by omega
    have hrest : sumSq as = 0 := by omega
    have ha_zero : a = 0 := by
      cases a with
      | ofNat n =>
        cases n with
        | zero => rfl
        | succ m =>
          have hpos : (0 : Int) < ((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int) :=
            Int.mul_pos (by omega) (by omega)
          have hEq : (Int.ofNat (m + 1)) * (Int.ofNat (m + 1)) =
              ((m + 1 : Nat) : Int) * ((m + 1 : Nat) : Int) := rfl
          rw [hEq] at ha0
          omega
      | negSucc n =>
        have h1 : (Int.negSucc n) * (Int.negSucc n) = (((n + 1) * (n + 1) : Nat) : Int) := by
          simp [Int.negSucc_mul_negSucc]
        rw [h1] at ha0
        have hpos : 0 < (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos n)
        omega
    intro x hx
    cases hx with
    | head => exact ha_zero
    | tail _ hmem => exact ih hrest x hmem
