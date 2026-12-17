-- Prove2me | solution 1 for GlobalTheory.GoodMetric.DiscrDvd.isRelPrime_X_sub_X
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T11:29:20.313586+00:00
-- url     : https://prove2.me/submissions/389f1146-f2fb-495b-8cc3-1c35e7d89817

import Mathlib

open AlgebraicGeometry CategoryTheory MvPolynomial NumberField

theorem solution {σ : Type} {a b c d : σ} (h : a ≠ b) (h' : c ≠ d)
    (hn : (c ≠ a ∧ c ≠ b) ∨ (d ≠ a ∧ d ≠ b)) :
    IsRelPrime (X a - X b : MvPolynomial σ ℝ) (X c - X d) := by
  classical
  have hc : coeff (Finsupp.single a 1) (X a - X b : MvPolynomial σ ℝ) = 1 := by
    simp [coeff_X', Finsupp.single_eq_single_iff, h, Ne.symm h]
  have hirr : Irreducible (X a - X b : MvPolynomial σ ℝ) := by
    apply irreducible_of_totalDegree_eq_one
    · apply le_antisymm
      · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
      · have := le_totalDegree (s := Finsupp.single a 1) (p := (X a - X b : MvPolynomial σ ℝ))
          (by rw [mem_support_iff, hc]; norm_num)
        simpa using this
    · intro x hx; exact isUnit_of_dvd_one (hc ▸ hx _)
  rw [hirr.isRelPrime_iff_not_dvd]
  rintro ⟨q, hq⟩
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := congrArg (eval (fun i => if i = c then (1:ℝ) else 0)) hq
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h'] at this
  · have := congrArg (eval (fun i => if i = d then (1:ℝ) else 0)) hq
    simp [Ne.symm h1, Ne.symm h2, h'] at this
