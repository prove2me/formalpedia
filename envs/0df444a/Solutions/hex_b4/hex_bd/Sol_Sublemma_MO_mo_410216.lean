-- Prove2me | solution 1 for Sublemma.MO.mo_410216
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:46:04.952353+00:00
-- url     : https://prove2.me/submissions/810d7df5-bf0d-4c09-8d4e-9a554eb46eb8

import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

open Polynomial

theorem solution : let X : Polynomial ℚ := Polynomial.X
    IsCoprime (X ^ 2 - 2) (2 * X) ∧
    ((X ^ 2 - 2) ^ 2 + (2 * X) ^ 2 = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2)) ∧
    ¬ IsUnit (X ^ 2 - 2 * X + 2) ∧ ¬ IsUnit (X ^ 2 + 2 * X + 2) := by
  intro Y
  simp only [Y]
  refine ⟨⟨C (-1 / 2 : ℚ), C (1 / 4 : ℚ) * X, ?_⟩, by ring, ?_, ?_⟩
  · have h2 : (2 : ℚ[X]) = C 2 := (map_ofNat C 2).symm
    rw [h2]
    have e : C (-1 / 2 : ℚ) * (X ^ 2 - C 2) + C (1 / 4) * X * (C 2 * X) =
        C (-1 / 2 * -2 : ℚ) + C (-1 / 2 + 1 / 4 * 2 : ℚ) * X ^ 2 := by
      simp only [map_mul, map_add, map_neg]
      ring
    rw [e]
    norm_num
  · apply Polynomial.not_isUnit_of_natDegree_pos
    have : (X ^ 2 - 2 * X + 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    omega
  · apply Polynomial.not_isUnit_of_natDegree_pos
    have : (X ^ 2 + 2 * X + 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    omega
