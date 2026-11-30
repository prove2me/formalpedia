-- Prove2me | solution 1 for PvsNP.BooleanTranslationDegree.exists_normalized_restriction_on_parallel_affine_cube
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:45:32.147046+00:00
-- url     : https://prove2.me/submissions/fe652cf1-851f-4c3e-a09f-bdbc232517ad

import Mathlib

set_option autoImplicit false

open MvPolynomial
open scoped BigOperators

namespace AffineTranslationProof

variable {I J R : Type} [CommRing R]

private theorem affine_factor_degree (form : MvPolynomial J R) (offset : R)
    (degree : form.totalDegree ≤ 1) : (form + C offset).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le degree (by simp))

private theorem affine_product_degree (term : Finset I) (forms : I → MvPolynomial J R)
    (offset : I → R) (degree : ∀ i, (forms i).totalDegree ≤ 1) :
    (∏ i ∈ term, (forms i + C (offset i))).totalDegree ≤ term.card := by
  classical
  induction term using Finset.induction_on with
  | empty => simp
  | @insert i rest fresh ih =>
    rw [Finset.prod_insert fresh, Finset.card_insert_of_notMem fresh]
    refine (totalDegree_mul _ _).trans ?_
    have factor := affine_factor_degree (forms i) (offset i) (degree i)
    omega

/-- Changing only the offsets in a product of affine-linear factors
    cancels its top degree. The zero polynomial has degree zero here. -/
private theorem affine_product_difference_degree (term : Finset I)
    (forms : I → MvPolynomial J R) (first second : I → R)
    (degree : ∀ i, (forms i).totalDegree ≤ 1) :
    ((∏ i ∈ term, (forms i + C (first i))) -
      (∏ i ∈ term, (forms i + C (second i)))).totalDegree ≤ term.card - 1 := by
  classical
  induction term using Finset.induction_on with
  | empty => simp
  | @insert i rest fresh ih =>
    let left := ∏ j ∈ rest, (forms j + C (first j))
    let right := ∏ j ∈ rest, (forms j + C (second j))
    have split :
        (forms i + C (first i)) * left - (forms i + C (second i)) * right =
          C (first i - second i) * left + (forms i + C (second i)) * (left - right) := by
      rw [map_sub]
      ring
    rw [Finset.prod_insert fresh, Finset.prod_insert fresh, Finset.card_insert_of_notMem fresh]
    change ((forms i + C (first i)) * left -
      (forms i + C (second i)) * right).totalDegree ≤ rest.card + 1 - 1
    rw [split, Nat.add_sub_cancel]
    apply (totalDegree_add _ _).trans
    refine max_le ?_ ?_
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact affine_product_degree rest forms first degree
    · by_cases empty : rest = ∅
      · simp [left, right, empty]
      · have positive := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
        exact (totalDegree_mul _ _).trans
          ((Nat.add_le_add (affine_factor_degree _ _ (degree i)) ih).trans (by omega))

noncomputable def affineSubstitution (forms : I → MvPolynomial J R)
    (offset : I → R) : MvPolynomial I R →+* MvPolynomial J R :=
  eval₂Hom C (fun i => forms i + C (offset i))

theorem eval_affineSubstitution (p : MvPolynomial I R) (forms : I → MvPolynomial J R)
    (offset : I → R) (point : J → R) :
    eval point (affineSubstitution forms offset p) =
      eval (fun i => eval point (forms i) + offset i) p := by
  change eval point (eval₂ C (fun i => forms i + C (offset i)) p) = _
  rw [← eval_assoc]
  simp [Function.comp_def]

/-- The degree drop also holds with repeated powers in the input polynomial. -/
theorem affineSubstitution_difference_totalDegree_le (p : MvPolynomial I R)
    (forms : I → MvPolynomial J R) (first second : I → R)
    (degree : ℕ) (formsDegree : ∀ i, (forms i).totalDegree ≤ 1)
    (pDegree : p.totalDegree ≤ degree + 1) :
    (affineSubstitution forms first p - affineSubstitution forms second p).totalDegree ≤
      degree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  apply totalDegree_finsetSum_le
  intro exp member
  simp only [affineSubstitution, eval₂Hom_monomial, ← mul_sub]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  let factors := exp.support.sigma (fun i => Finset.range (exp i))
  have prod_eq (offset : I → R) :
      exp.prod (fun i e => (forms i + C (offset i)) ^ e) =
        ∏ a ∈ factors, (forms a.1 + C (offset a.1)) := by
    dsimp only [factors]
    rw [Finsupp.prod, Finset.prod_sigma]
    simp
  have factorsCard : factors.card = exp.sum (fun _ e => e) := by
    simp [factors, Finset.card_sigma, Finsupp.sum]
  rw [prod_eq first, prod_eq second]
  have top : factors.card ≤ degree + 1 :=
    factorsCard.trans_le ((le_totalDegree member).trans pDegree)
  exact (affine_product_difference_degree factors
    (fun a => forms a.1) (fun a => first a.1) (fun a => second a.1)
    (fun a => formsDegree a.1)).trans (by omega)

/-- Constancy on one affine cube lowers the degree of the normalized
    restriction to every parallel cube, even for an arbitrary input
    multivariate polynomial with repeated powers. -/
theorem exists_normalized_restriction_on_parallel_affine_cube
    (p : MvPolynomial I R) (forms : I → MvPolynomial J R)
    (reference target : I → R) (degree : ℕ)
    (formsDegree : ∀ i, (forms i).totalDegree ≤ 1)
    (pDegree : p.totalDegree ≤ degree + 1)
    (constant : R)
    (constancy : ∀ point : J → R,
      eval (fun i => eval point (forms i) + reference i) p = constant)
    (base : J → R) :
    ∃ q : MvPolynomial J R, q.totalDegree ≤ degree ∧
      ∀ point : J → R, eval point q =
        eval (fun i => eval point (forms i) + target i) p -
          eval (fun i => eval base (forms i) + target i) p := by
  let delta := affineSubstitution forms target p - affineSubstitution forms reference p
  let adjustment := constant - eval (fun i => eval base (forms i) + target i) p
  have deltaDegree : delta.totalDegree ≤ degree :=
    affineSubstitution_difference_totalDegree_le p forms target reference degree formsDegree pDegree
  refine ⟨delta + C adjustment, (totalDegree_add _ _).trans (max_le deltaDegree (by simp)), ?_⟩
  intro point
  simp only [eval_add, eval_C, delta, eval_sub, eval_affineSubstitution, constancy, adjustment]
  ring

end AffineTranslationProof

theorem solution {I J R : Type} [CommRing R]
    (p : MvPolynomial I R) (forms : I → MvPolynomial J R)
    (reference target : I → R) (degree : ℕ)
    (formsDegree : ∀ i, (forms i).totalDegree ≤ 1)
    (pDegree : p.totalDegree ≤ degree + 1)
    (constant : R)
    (constancy : ∀ point : J → R,
      eval (fun i => eval point (forms i) + reference i) p = constant)
    (base : J → R) :
    ∃ q : MvPolynomial J R, q.totalDegree ≤ degree ∧
      ∀ point : J → R, eval point q =
        eval (fun i => eval point (forms i) + target i) p -
          eval (fun i => eval base (forms i) + target i) p := by
  exact AffineTranslationProof.exists_normalized_restriction_on_parallel_affine_cube p forms
    reference target degree formsDegree pDegree constant constancy base
