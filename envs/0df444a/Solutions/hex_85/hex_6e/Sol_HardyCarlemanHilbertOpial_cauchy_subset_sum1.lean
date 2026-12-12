-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.cauchy_subset_sum1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:00:03.155497+00:00
-- url     : https://prove2.me/submissions/751b6ff1-386b-4483-a728-ed288b4ac694

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial
theorem solution (w f : Nat → Int)
    (hw : ∀ k, 1 ≤ k → w k = 0 ∨ w k = 1)
    (hf0 : ∀ k, 1 ≤ k → w k = 0 → f k = 0) :
    ∀ N : Nat, (sum1 f N) ^ 2 ≤ sum1 w N * sum1 (fun k => f k ^ 2) N := by
  intro N
  induction N with
  | zero => simp [sum1]
  | succ n ih =>
    simp only [sum1]
    have hs : 0 ≤ sum1 w n := by
      clear ih
      induction n with
      | zero => simp [sum1]
      | succ m ihm =>
        simp only [sum1]
        have : 0 ≤ w (m+1) := by rcases hw (m+1) (by omega) with h|h <;> omega
        omega
    have hq : 0 ≤ sum1 (fun k => f k ^ 2) n := by
      clear ih hs
      induction n with
      | zero => simp [sum1]
      | succ m ihm => simp only [sum1]; nlinarith [sq_nonneg (f (m+1))]
    rcases hw (n+1) (by omega) with h|h
    · have := hf0 (n+1) (by omega) h
      rw [h, this]; simpa using ih
    · rw [h]
      rcases hs.lt_or_eq with hp | hz
      · have key : 2 * sum1 f n * f (n+1) ≤ sum1 w n * f (n+1)^2 + sum1 (fun k => f k ^ 2) n := by
          by_contra hc
          push_neg at hc
          have h1 := mul_lt_mul_of_pos_left hc hp
          nlinarith [sq_nonneg (sum1 w n * f (n+1) - sum1 f n)]
        nlinarith
      · rw [← hz] at ih ⊢
        have : sum1 f n = 0 := by nlinarith [sq_nonneg (sum1 f n)]
        rw [this]; nlinarith [sq_nonneg (f (n+1))]
