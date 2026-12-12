-- Prove2me | solution 1 for CovariantQECGeometry.minkowski_l2_list_squared
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:55:08.742335+00:00
-- url     : https://prove2.me/submissions/a68165b2-c9d1-4b19-a80a-af9f70360787

import Mathlib
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
open CovariantQECGeometry

theorem sq_nonneg_aux (c d : Int) : ∀ xs : List (Int × Int),
    0 ≤ c*c*sumSqFst xs - 2*c*d*sumProd xs + d*d*sumSqSnd xs := by
  intro xs
  induction xs with
  | nil => simp [sumSqFst, sumProd, sumSqSnd]
  | cons p xs ih =>
    obtain ⟨a, b⟩ := p
    simp only [sumSqFst, sumProd, sumSqSnd]
    nlinarith [sq_nonneg (c*a - d*b)]

theorem fnn : ∀ xs : List (Int × Int), 0 ≤ sumSqFst xs := by
  intro xs; induction xs with
  | nil => simp [sumSqFst]
  | cons p xs ih => obtain ⟨a,b⟩ := p; simp only [sumSqFst]; nlinarith [mul_self_nonneg a]

theorem zero_aux : ∀ xs : List (Int × Int), sumSqFst xs = 0 → sumProd xs = 0 := by
  intro xs; induction xs with
  | nil => intro _; simp [sumProd]
  | cons p xs ih =>
    obtain ⟨a,b⟩ := p
    intro h
    simp only [sumSqFst] at h
    have h1 := fnn xs
    have ha : a * a = 0 := by nlinarith [mul_self_nonneg a]
    have ha' : a = 0 := by simpa using ha
    have := ih (by nlinarith)
    simp [sumProd, ha', this]

theorem add_aux : ∀ xs : List (Int × Int),
    sumSqAdd xs = sumSqFst xs + sumSqSnd xs + 2 * sumProd xs := by
  intro xs; induction xs with
  | nil => simp [sumSqAdd, sumSqFst, sumSqSnd, sumProd]
  | cons p xs ih => obtain ⟨a,b⟩ := p; simp only [sumSqAdd, sumSqFst, sumSqSnd, sumProd]; rw [ih]; ring

theorem solution (xs : List (Int × Int)) :
    (sumSqAdd xs - sumSqFst xs - sumSqSnd xs) ^ 2 ≤ 4 * sumSqFst xs * sumSqSnd xs := by
  have h := add_aux xs
  have e : sumSqAdd xs - sumSqFst xs - sumSqSnd xs = 2 * sumProd xs := by linarith
  rw [e]
  have hF := fnn xs
  rcases hF.eq_or_lt with h0 | hpos
  · have := zero_aux xs h0.symm
    rw [this, ← h0]; simp
  · have := sq_nonneg_aux (sumProd xs) (sumSqFst xs) xs
    have : 0 ≤ sumSqFst xs * (sumSqFst xs * sumSqSnd xs - sumProd xs ^ 2) := by nlinarith
    have := nonneg_of_mul_nonneg_right this hpos
    nlinarith
