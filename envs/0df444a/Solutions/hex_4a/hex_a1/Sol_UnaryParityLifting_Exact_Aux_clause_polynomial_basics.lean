-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.clause_polynomial_basics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:44.040278+00:00
-- url     : https://prove2.me/submissions/146efe2c-a8af-4f2f-bc12-2d147d00c7fb

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

open UnaryParityLifting.Exact

namespace BASClause

noncomputable def lfac {V : Type*} (l : V × Bool) : MvPolynomial V ℝ :=
  if l.2 then 1 - MvPolynomial.X l.1 else MvPolynomial.X l.1

lemma clausePolynomial_eq {V : Type*} (C : LiftSAParity.Clause V) :
    clausePolynomial C = ∏ l ∈ C, lfac l := rfl

lemma lfac_degreeOf {V : Type*} [DecidableEq V] (l : V × Bool) (w : V) :
    MvPolynomial.degreeOf w (lfac l) ≤ if l.1 = w then 1 else 0 := by
  rcases l with ⟨v, _ | _⟩
  · simp only [lfac, Bool.false_eq_true, if_false]
    rw [MvPolynomial.degreeOf_X]
    by_cases h : v = w
    · simp [h]
    · simp [h, Ne.symm h]
  · simp only [lfac, if_true]
    refine (MvPolynomial.degreeOf_sub_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X]
    by_cases h : v = w
    · simp [h]
    · simp [h, Ne.symm h]

lemma lfac_totalDegree {V : Type*} (l : V × Bool) : (lfac l).totalDegree ≤ 1 := by
  rcases l with ⟨v, _ | _⟩
  · simp [lfac, MvPolynomial.totalDegree_X]
  · simp only [lfac, if_true]
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]

lemma lfac_eval {V : Type*} (l : V × Bool) (x : V → Bool) :
    MvPolynomial.eval (fun v => realBit (x v)) (lfac l) = if x l.1 ≠ l.2 then 1 else 0 := by
  rcases l with ⟨v, _ | _⟩ <;> cases h : x v <;> simp [lfac, realBit, h]

end BASClause

open BASClause in
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (C : LiftSAParity.Clause V) :
    (NoTautology C → Multilinear (clausePolynomial C)) ∧
    (clausePolynomial C).totalDegree ≤ C.card ∧
    ∀ x : V → Bool, MvPolynomial.eval (fun v => realBit (x v)) (clausePolynomial C) =
      clauseIndicator C x := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro hC d hd w
    refine (MvPolynomial.le_degreeOf_of_mem_support w hd).trans ?_
    rw [clausePolynomial_eq]
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => lfac_degreeOf l w).trans ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    rcases a with ⟨va, ba⟩
    rcases b with ⟨vb, bb⟩
    simp only at ha hb
    obtain ⟨ha, rfl⟩ := ha
    obtain ⟨hb, rfl⟩ := hb
    by_contra hne
    have hba : ba ≠ bb := fun h => hne (by rw [h])
    apply hC vb
    cases ba <;> cases bb <;> simp_all
  · rw [clausePolynomial_eq]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun l _ => lfac_totalDegree l).trans ?_
    simp
  · intro x
    rw [clausePolynomial_eq, map_prod]
    simp_rw [lfac_eval]
    rw [Finset.prod_ite_zero, Finset.prod_const_one]
    unfold clauseIndicator LiftSAParity.Falsifies
    simp
