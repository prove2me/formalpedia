-- Prove2me | solution 1 for PvsNP.finite_field_local_rule_is_sum_of_stencil_monomials
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T18:21:20.871871+00:00
-- url     : https://prove2.me/submissions/5ae85a3d-eec4-41f1-a62d-093f56c9c4d1

import Mathlib

open scoped BigOperators

set_option autoImplicit false

namespace PvsNP.FiniteFieldStencilInterpolation

variable {K : Type*} [Field K] [Fintype K]

def equalIndicator (a b : K) : K := 1 - (a - b) ^ (Fintype.card K - 1)

theorem equalIndicator_value (a b : K) [DecidableEq K] :
    equalIndicator a b = if a = b then 1 else 0 := by
  by_cases equal : a = b
  · subst b
    have positive : Fintype.card K - 1 ≠ 0 := by
      have lower : 1 < Fintype.card K := Fintype.one_lt_card
      omega
    simp [equalIndicator, positive]
  · have nonzero : a - b ≠ 0 := sub_ne_zero.mpr equal
    simp [equalIndicator, equal, FiniteField.pow_card_sub_one_eq_one (a - b) nonzero]

/-- One fixed finite rule on a stencil is a fixed sum of products of
unary polynomials over the field. -/
theorem finite_rule_polynomial {I : Type*} [Fintype I] [DecidableEq I] (rule : (I → K) → K) (state : I → K) :
    (∑ localWord : I → K, rule localWord * ∏ j, equalIndicator (state j) (localWord j)) =
      rule state := by
  classical
  rw [Finset.sum_eq_single state]
  · simp [equalIndicator_value]
  · intro other _ different
    have neighbor : ∃ j, state j ≠ other j := by
      by_contra failure
      have same : state = other := funext (fun j => by
        by_contra mismatch
        exact failure ⟨j, mismatch⟩)
      exact different same.symm
    obtain ⟨j, differentAt⟩ := neighbor
    have zero : equalIndicator (state j) (other j) = 0 := by
      simp [equalIndicator_value, differentAt]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) zero, mul_zero]
  · simp

end PvsNP.FiniteFieldStencilInterpolation

theorem solution {K I : Type} [Field K] [Fintype K] [Fintype I] [DecidableEq I]
    (rule : (I → K) → K) (state : I → K) :
    (∑ localWord : I → K, rule localWord *
      ∏ j, (1 - (state j - localWord j) ^ (Fintype.card K - 1))) = rule state := by
  exact PvsNP.FiniteFieldStencilInterpolation.finite_rule_polynomial rule state
