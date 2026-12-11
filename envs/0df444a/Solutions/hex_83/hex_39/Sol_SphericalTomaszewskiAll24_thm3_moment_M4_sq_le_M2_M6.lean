-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm3_moment_M4_sq_le_M2_M6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:56:10.552104+00:00
-- url     : https://prove2.me/submissions/66e68e95-e209-49a3-bc03-9b61aa8d28a1

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem cs_aux : ∀ (as bs : List Int), as.length = bs.length →
    dotInt as bs * dotInt as bs ≤ dotInt as as * dotInt bs bs := by
  have nn : ∀ l : List Int, 0 ≤ dotInt l l := by
    intro l
    induction l with
    | nil => simp [dotInt]
    | cons x xs ih => simp only [dotInt]; nlinarith [mul_self_nonneg x]
  intro as
  induction as with
  | nil =>
    intro bs h
    cases bs with
    | nil => simp [dotInt]
    | cons _ _ => simp at h
  | cons a as ih =>
    intro bs h
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have h' : as.length = bs.length := by simpa using h
      have ih' := ih bs h'
      have hA := nn as
      have hB := nn bs
      simp only [dotInt]
      generalize dotInt as bs = P at *
      generalize dotInt as as = A at *
      generalize dotInt bs bs = B at *
      rcases hA.eq_or_lt with h0 | hpos
      · subst h0
        have : P = 0 := by nlinarith
        subst this
        nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_nonneg (mul_self_nonneg a) hB]
      · have key : 0 ≤ A * (a * a * B + A * (b * b) - 2 * a * b * P) := by
          nlinarith [sq_nonneg (a * P - A * b), mul_nonneg (mul_self_nonneg a) (sub_nonneg.2 ih')]
        have : 0 ≤ a * a * B + A * (b * b) - 2 * a * b * P := by
          by_contra hn
          push Not at hn
          nlinarith
        nlinarith

theorem solution (xs : List Int) :
    let m2 := dotInt xs xs
    let m4 := dotInt xs (xs.map (fun x => x * x * x))
    let m6 := dotInt (xs.map (fun x => x * x * x)) (xs.map (fun x => x * x * x))
    m4 * m4 ≤ m2 * m6 := by
  intro m2 m4 m6
  exact cs_aux xs (xs.map (fun x => x * x * x)) (by simp)
