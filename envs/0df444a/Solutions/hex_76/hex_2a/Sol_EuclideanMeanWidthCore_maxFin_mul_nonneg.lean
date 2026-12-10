-- Prove2me | solution 1 for EuclideanMeanWidthCore.maxFin_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:57:16.990273+00:00
-- url     : https://prove2.me/submissions/bd69d7bd-28e1-49e7-98ff-df7d2bf1c1a7

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution (n : Nat) (f : Fin (n + 1) → Int) (c : Int) (hc : 0 ≤ c) :
    maxFin n (fun i => c * f i) = c * maxFin n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [maxFin, ih]
    let a := maxFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b := f ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    change max (c * a) (c * b) = c * max a b
    by_cases h : a ≤ b
    · have hmul : c * a ≤ c * b := Int.mul_le_mul_of_nonneg_left h hc
      rw [Int.max_eq_right h, Int.max_eq_right hmul]
    · have hgt : b ≤ a := by omega
      have hmul : c * b ≤ c * a := Int.mul_le_mul_of_nonneg_left hgt hc
      rw [Int.max_eq_left hgt, Int.max_eq_left hmul]
