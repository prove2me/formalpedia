-- Prove2me | solution 1 for OnePointComplexity.Dictionary.proposition_2_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-29T15:07:45.463013+00:00
-- url     : https://prove2.me/submissions/03a1eb77-5282-4376-bda4-7cf6dee1561f

import Definitions.hex_68.hex_cd.Def_OnePointComplexity_Dictionary_FiniteSeries

open OnePointComplexity.Dictionary

theorem solution (I : Instance) (hne : I.feasible.Nonempty) :
    (costPolynomial I).natTrailingDegree = optimum I ∧
    (costPolynomial I).coeff (costPolynomial I).natTrailingDegree = optimalCount I ∧
    theta I 0 = (feasibleCount I : ℂ) ∧
    (costPolynomial I).support = spectrum I ∧
    (∀ k : ℕ, (costPolynomial I).coeff k =
      (I.feasible.filter fun F => setCost I F = k).card) := by
  classical
  have hcoeff : ∀ k : ℕ, (costPolynomial I).coeff k =
      (I.feasible.filter fun F => setCost I F = k).card := by
    intro k
    simp only [costPolynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.card_filter]
  have hsupp : (costPolynomial I).support = spectrum I := by
    ext k
    rw [Polynomial.mem_support_iff, hcoeff, OnePointComplexity.Dictionary.spectrum, Finset.mem_image]
    simp only [ne_eq, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_forall,
      not_not]
    constructor
    · rintro ⟨F, hF, h⟩; exact ⟨F, hF, h⟩
    · rintro ⟨F, hF, h⟩; exact ⟨F, hF, h⟩
  have hspec : (spectrum I).Nonempty := hne.image _
  have hp0 : costPolynomial I ≠ 0 := by
    intro h
    have : (costPolynomial I).support = ∅ := by rw [h]; simp
    rw [hsupp] at this
    exact hspec.ne_empty this
  have htd : (costPolynomial I).natTrailingDegree = optimum I := by
    rw [Polynomial.natTrailingDegree_eq_support_min' hp0, optimum, dif_pos hspec]
    congr 1
  refine ⟨htd, ?_, ?_, hsupp, hcoeff⟩
  · rw [htd, hcoeff]; rfl
  · simp [theta, feasibleCount]
