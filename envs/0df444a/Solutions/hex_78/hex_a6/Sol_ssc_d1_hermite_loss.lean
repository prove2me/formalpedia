-- Prove2me | solution 1 for ssc_d1_hermite_loss
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.561382+00:00
-- url     : https://prove2.me/submissions/4b66eb65-3bf6-42cd-bdac-1cb201f45d9d

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
private theorem moment (m : ℕ) :
    (Finset.range m).sum (fun k => ((k+1:ℕ):ℚ)^2/(2:ℚ)^(k+1)) =
        6 - ((m:ℚ)^2+4*m+6)/(2:ℚ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    field_simp
    ring

theorem solution (u i m h D : ℕ) :
    -(6*(D:ℚ)*h) ≤ (D:ℚ) * (Finset.range m).sum (fun k =>
      ((k+1:ℕ):ℚ) / (2:ℚ)^(k+1) *
      ((h:ℚ)*((u-(i+(k+1)):ℕ):ℚ) - (h:ℚ)*((u-i:ℕ):ℚ))) := by
  let q := fun j : ℕ => (h:ℚ)*((u-j:ℕ):ℚ)
  have drop (j : ℕ) : -(h:ℚ)*j ≤ q (i+j) - q i := by
    have hc : u-i ≤ (u-(i+j)) + j := by omega
    have casting : ((u-i:ℕ):ℚ) ≤ ((u-(i+j):ℕ):ℚ) + (j:ℚ) := by exact_mod_cast hc
    dsimp [q]
    nlinarith [mul_le_mul_of_nonneg_left casting (show (0:ℚ) ≤ h by positivity)]
  have small : (Finset.range m).sum (fun k => ((k+1:ℕ):ℚ)^2/(2:ℚ)^(k+1)) ≤ 6 := by
    rw [moment]
    have : 0 ≤ ((m:ℚ)^2+4*m+6)/(2:ℚ)^m := by positivity
    linarith
  have lower : -(h:ℚ) * (Finset.range m).sum (fun k => ((k+1:ℕ):ℚ)^2/(2:ℚ)^(k+1)) ≤
      (Finset.range m).sum (fun k => ((k+1:ℕ):ℚ)/(2:ℚ)^(k+1) * (q (i+(k+1))-q i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    calc
      _ = ((k+1:ℕ):ℚ)/(2:ℚ)^(k+1) * (-(h:ℚ)*((k+1:ℕ):ℚ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (drop (k+1)) (by positivity)
  have final := mul_le_mul_of_nonneg_left lower (show (0:ℚ) ≤ D by positivity)
  have six := mul_le_mul_of_nonneg_left small (show 0 ≤ (D:ℚ)*h by positivity)
  dsimp [q] at final
  nlinarith
