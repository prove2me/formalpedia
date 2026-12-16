-- Prove2me | solution 1 for Sublemma.MO.mo_67553
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:47:07.342344+00:00
-- url     : https://prove2.me/submissions/fbe8e06f-c0b1-4f83-8534-502f37b9670d

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

theorem solution :
    (∀ (R : Type) [CommRing R] (fx gx a b : R),
      (fx - a) * (gx - b) + a * (gx - b) + b * (fx - a) = fx * gx - a * b) ∧
    (∀ (n : ℕ), 0 < n → ∀ f g : Fin n → ℝ,
      (∑ i, (f i - (∑ j, f j) / n) * (g i - (∑ j, g j) / n)) / n =
        (∑ i, f i * g i) / n - ((∑ j, f j) / n) * ((∑ j, g j) / n)) := by
  refine ⟨fun R _ fx gx a b => by ring, ?_⟩
  intro n hn f g
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have e : ∑ i, (f i - (∑ j, f j) / n) * (g i - (∑ j, g j) / n) =
      ∑ i, f i * g i - (∑ j, f j) * (∑ j, g j) / n := by
    have h : ∀ i, (f i - (∑ j, f j) / n) * (g i - (∑ j, g j) / n) =
        f i * g i - f i * ((∑ j, g j) / n) - ((∑ j, f j) / n) * g i +
          ((∑ j, f j) / n) * ((∑ j, g j) / n) := fun i => by ring
    simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [e]
  field_simp
