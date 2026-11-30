-- Prove2me | solution 1 for UnaryParityLifting.Exact.Aux.term_polynomial_basics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:15:06.579144+00:00
-- url     : https://prove2.me/submissions/75eec259-e9f3-4600-9eb7-91e8c02470f2

import Mathlib
import Definitions.hex_83.hex_2e.Def_UnaryParityLifting_Exact_conicalRepresentations

open UnaryParityLifting.Exact

namespace BASTerm

noncomputable def fac {V : Type*} (o : Option Bool) (v : V) : MvPolynomial V ℝ :=
  match o with
  | none => 1
  | some true => MvPolynomial.X v
  | some false => 1 - MvPolynomial.X v

lemma termPolynomial_eq {V : Type*} [Fintype V] [DecidableEq V] (t : Term V) :
    termPolynomial t = ∏ v, fac (t v) v := rfl

lemma fac_degreeOf {V : Type*} [DecidableEq V] (o : Option Bool) (v w : V) :
    MvPolynomial.degreeOf w (fac o v) ≤ if v = w then 1 else 0 := by
  rcases o with _ | _ | _
  · simp [fac]
  · refine (MvPolynomial.degreeOf_sub_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X]
    by_cases h : v = w <;> simp [h, eq_comm]
  · simp only [fac]
    rw [MvPolynomial.degreeOf_X]
    by_cases h : v = w <;> simp [h, eq_comm]

lemma fac_totalDegree {V : Type*} (o : Option Bool) (v : V) :
    (fac o v).totalDegree ≤ if o.isSome then 1 else 0 := by
  rcases o with _ | _ | _
  · simp [fac]
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  · simp [fac, MvPolynomial.totalDegree_X]

lemma fac_eval {V : Type*} (o : Option Bool) (v : V) (x : V → Bool) :
    MvPolynomial.eval (fun v => realBit (x v)) (fac o v) =
      if (∀ b, o = some b → x v = b) then 1 else 0 := by
  rcases o with _ | _ | _
  · simp [fac]
  · cases h : x v <;> simp [fac, realBit, h]
  · cases h : x v <;> simp [fac, realBit, h]

end BASTerm

open BASTerm in
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (t : Term V) :
    Multilinear (termPolynomial t) ∧ (termPolynomial t).totalDegree ≤ termDegree t ∧
    ∀ x : V → Bool, termValue t x = if (∀ v b, t v = some b → x v = b) then 1 else 0 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro d hd w
    refine (MvPolynomial.le_degreeOf_of_mem_support w hd).trans ?_
    rw [termPolynomial_eq]
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun v _ => fac_degreeOf (t v) v w).trans ?_
    simp
  · rw [termPolynomial_eq]
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun v _ => fac_totalDegree (t v) v).trans ?_
    unfold termDegree
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  · intro x
    unfold termValue
    rw [termPolynomial_eq, map_prod]
    simp_rw [fac_eval]
    rw [Finset.prod_ite_zero]
    simp only [Finset.prod_const_one, Finset.mem_univ, true_implies]
