-- Prove2me | solution 1 for APSCounting893.Main.field_separating_bad_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:39:31.303291+00:00
-- url     : https://prove2.me/submissions/a276e62c-e5a9-483f-a0ad-2a6dff307a28

import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Classical
noncomputable def fieldSeparatingDifference {K : Type} [Field K] {n : ℕ}
    (y z : Affine K n) : Polynomials K n :=
  ∑ i, C (y i - z i) * X i

lemma field_separating_difference_nonzero {K : Type} [Field K] {n : ℕ}
    (y z : Affine K n) (h : y ≠ z) : fieldSeparatingDifference y z ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ z i := by
    by_contra hn
    push Not at hn
    exact h (funext hn)
  let delta : Fin n → K := fun j => if j = i then 1 else 0
  have hEval : eval delta (fieldSeparatingDifference y z) = y i - z i := by
    simp [fieldSeparatingDifference, delta, map_sum, mul_ite]
  intro hz
  rw [hz, map_zero] at hEval
  exact (sub_ne_zero.mpr hi) hEval.symm

lemma field_separating_difference_eval {K : Type} [Field K] {n : ℕ}
    (lam y z : Affine K n) :
    eval lam (fieldSeparatingDifference y z) =
      (∑ i, lam i * y i) - ∑ i, lam i * z i := by
  simp only [fieldSeparatingDifference, map_sum, map_mul, eval_C, eval_X]
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring

lemma field_separating_difference_degree {K : Type} [Field K] {n : ℕ}
    (y z : Affine K n) : (fieldSeparatingDifference y z).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i hi
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simp only [totalDegree_C, totalDegree_X, zero_add, le_refl])

lemma field_separating_bad_polynomial_proof
    (K : Type) [Field K] (n : ℕ) (S : Finset (Affine K n)) :
    ∃ q : Polynomials K n, q ≠ 0 ∧ q.totalDegree ≤ S.card^2 ∧
      (∀ lam, eval lam q ≠ 0 →
        Set.InjOn (fun y : Affine K n => ∑ j, lam j * y j) (S : Set _)) ∧
      (∀ B : Finset K, B.Nonempty →
        ((Fintype.piFinset fun _ : Fin n => B).filter
          (fun lam => ¬ Set.InjOn (fun y : Affine K n => ∑ j, lam j * y j)
            (S : Set _))).card / ((B.card : ℚ≥0)^n) ≤ (S.card^2 : ℚ≥0) / B.card) := by
  classical
  let pairs : Finset (Affine K n × Affine K n) :=
    (S.product S).filter (fun yz => yz.1 ≠ yz.2)
  let q : Polynomials K n := ∏ yz ∈ pairs, fieldSeparatingDifference yz.1 yz.2
  have hq : q ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun yz hyz => field_separating_difference_nonzero _ _ (Finset.mem_filter.mp hyz).2)
  have hCard : pairs.card ≤ S.card^2 := by
    calc
      pairs.card ≤ (S.product S).card := Finset.card_filter_le _ _
      _ = S.card^2 := by rw [Finset.product_eq_sprod, Finset.card_product, pow_two]
  have hDegree : q.totalDegree ≤ S.card^2 := by
    exact (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum (fun yz _ => field_separating_difference_degree yz.1 yz.2)).trans
        (by simpa using hCard))
  have hGood : ∀ lam, eval lam q ≠ 0 →
      Set.InjOn (fun y : Affine K n => ∑ j, lam j * y j) (S : Set _) := by
    intro lam hAvoid y hy z hz hEq
    by_contra hne
    have hPair : (y,z) ∈ pairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hz⟩,hne⟩
    have hFactors : ∀ yz ∈ pairs, eval lam (fieldSeparatingDifference yz.1 yz.2) ≠ 0 := by
      simpa only [q, map_prod, Finset.prod_ne_zero_iff] using hAvoid
    have hBad := hFactors (y,z) hPair
    rw [field_separating_difference_eval] at hBad
    change (∑ i, lam i * y i) - ∑ i, lam i * z i ≠ 0 at hBad
    change (∑ i, lam i * y i) = ∑ i, lam i * z i at hEq
    rw [hEq, sub_self] at hBad
    exact hBad rfl
  refine ⟨q, hq, hDegree, hGood, ?_⟩
  intro B hB
  have hSZ := MvPolynomial.schwartz_zippel_totalDegree hq B
  have hCount :
      ((Fintype.piFinset fun _ : Fin n => B).filter
        (fun lam => ¬ Set.InjOn (fun y : Affine K n => ∑ j, lam j * y j)
          (S : Set _))).card ≤
      ((Fintype.piFinset fun _ : Fin n => B).filter (fun lam => eval lam q = 0)).card := by
    apply Finset.card_le_card
    intro lam hLam
    obtain ⟨hIn, hBad⟩ := Finset.mem_filter.mp hLam
    refine Finset.mem_filter.mpr ⟨hIn, ?_⟩
    by_contra hne
    exact hBad (hGood lam hne)
  calc
    _ ≤ ((Fintype.piFinset fun _ : Fin n => B).filter
        (fun lam => eval lam q = 0)).card / ((B.card : ℚ≥0)^n) := by gcongr
    _ ≤ (q.totalDegree : ℚ≥0) / B.card := hSZ
    _ ≤ (S.card^2 : ℚ≥0) / B.card := by gcongr; exact_mod_cast hDegree
end APSCounting893.Main
end Component_0

open APSCounting893.Main
open MvPolynomial Classical
theorem solution
    (K : Type) [Field K] (n : ℕ) (S : Finset (Affine K n)) :
    ∃ q : Polynomials K n, q ≠ 0 ∧ q.totalDegree ≤ S.card^2 ∧
      (∀ lam, eval lam q ≠ 0 →
        Set.InjOn (fun y : Affine K n => ∑ j, lam j * y j) (S : Set _)) ∧
      (∀ B : Finset K, B.Nonempty →
        ((Fintype.piFinset fun _ : Fin n => B).filter
          (fun lam => ¬ Set.InjOn (fun y : Affine K n => ∑ j, lam j * y j)
            (S : Set _))).card / ((B.card : ℚ≥0)^n) ≤ (S.card^2 : ℚ≥0) / B.card) := by
  exact field_separating_bad_polynomial_proof K n S

