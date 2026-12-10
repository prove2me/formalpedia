-- Prove2me | solution 1 for EuclideanMeanWidthCore.minFin_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:57:28.222764+00:00
-- url     : https://prove2.me/submissions/48dc3ab6-0d07-4dac-91a3-51206d38e0c4

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution (n : Nat) (f : Fin (n + 1) → Int) (c : Int) (hc : 0 ≤ c) :
    minFin n (fun i => c * f i) = c * minFin n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [minFin, ih]
    let a := minFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    change min (c * a) (c * b) = c * min a b
    by_cases h : a ≤ b
    · have hmul : c * a ≤ c * b := Int.mul_le_mul_of_nonneg_left h hc
      rw [Int.min_eq_left h, Int.min_eq_left hmul]
    · have hgt : b ≤ a := by omega
      have hmul : c * b ≤ c * a := Int.mul_le_mul_of_nonneg_left hgt hc
      rw [Int.min_eq_right hgt, Int.min_eq_right hmul]
