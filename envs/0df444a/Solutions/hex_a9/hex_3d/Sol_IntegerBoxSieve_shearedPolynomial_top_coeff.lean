-- Prove2me | solution 1 for IntegerBoxSieve.shearedPolynomial_top_coeff
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:57:22.804765+00:00
-- url     : https://prove2.me/submissions/299dcee1-8789-4edf-8b81-2d833d3c8c24

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear

set_option autoImplicit false


section



namespace IntegerBoxSieve

open MvPolynomial



@[simp] private theorem shearEquiv_X_zero {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) :
    shearEquiv c (X 0) = X 0 := by simp [shearEquiv]

@[simp] private theorem shearEquiv_X_succ {R : Type*} [CommRing R] {n : ℕ} (c : Fin n → R) (i : Fin n) :
    shearEquiv c (X i.succ) = X i.succ + C (c i) * X 0 := by simp [shearEquiv]



private theorem coeff_prod {A ι : Type*} [CommSemiring A] (s : Finset ι)
    (f : ι → Polynomial A) (d : ι → ℕ) (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le
        (h a (Finset.mem_insert_self _ _))
        ((Polynomial.natDegree_prod_le _ _).trans
          (Finset.sum_le_sum (fun i hi => h i (Finset.mem_insert_of_mem hi)))),
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi))]

/-- The degree in the distinguished variable is at most the total
degree. Its coefficient in that degree is the top homogeneous part
evaluated in the direction given by the shear. -/
theorem _root_.solution {R : Type*} [CommRing R] {n : ℕ}
    (c : Fin n → R) (f : MvPolynomial (Fin (n+1)) R) :
    (shearedPolynomial c f).natDegree ≤ f.totalDegree ∧
    (shearedPolynomial c f).coeff f.totalDegree =
      C ((homogeneousComponent f.totalDegree f).eval (Fin.cases 1 c)) := by
  classical
  let S := shearedPolynomial c
  let L (i : Fin (n+1)) := S (X i)
  let v : Fin (n+1) → R := Fin.cases 1 c
  have hSC (a : R) : S (C a) = Polynomial.C (C a) := by
    simpa only [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply] using S.commutes a
  have hL (i : Fin (n+1)) : (L i).natDegree ≤ 1 ∧ (L i).coeff 1 = C (v i) := by
    cases i using Fin.cases with
    | zero =>
      simpa [L,S,v,shearedPolynomial,finSuccEquiv_X_zero] using
        (show (Polynomial.X : Polynomial (MvPolynomial (Fin n) R)).natDegree ≤ 1 from
          Polynomial.natDegree_X_le)
    | succ i =>
      have hl : L i.succ = Polynomial.C (X i) + Polynomial.C (C (c i)) * Polynomial.X := by
        simp only [L,S,shearedPolynomial,AlgEquiv.trans_apply,shearEquiv_X_succ,map_add,map_mul,
          finSuccEquiv_X_zero,finSuccEquiv_X_succ,finSuccEquiv_apply R n (C (c i)),eval₂Hom_C,RingHom.comp_apply]
      rw [hl]
      constructor
      · exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
          ((Polynomial.natDegree_mul_le).trans (by simpa using Polynomial.natDegree_X_le)))
      · simp [v, Polynomial.coeff_add, Polynomial.coeff_C]
  have hmon (s : Fin (n+1) →₀ ℕ) (a : R) : S (monomial s a) =
      Polynomial.C (C a) * ∏ i, (L i) ^ s i := by
    simp only [monomial_eq, Finsupp.prod_pow, map_mul, map_pow, map_prod, hSC, L]
  have hdeg (s : Fin (n+1) →₀ ℕ) (a : R) : (S (monomial s a)).natDegree ≤ s.degree := by
    rw [hmon, Finsupp.degree_eq_sum]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ =>
      by simpa using Polynomial.natDegree_pow_le_of_le (s i) (hL i).1)
  have hcoeff (s : Fin (n+1) →₀ ℕ) (a : R) :
      (S (monomial s a)).coeff s.degree = C ((monomial s a).eval v) := by
    rw [hmon, Polynomial.coeff_C_mul, Finsupp.degree_eq_sum, coeff_prod]
    · have hp (i : Fin (n+1)) : ((L i) ^ s i).coeff (s i) = (C (v i)) ^ s i := by
        simpa only [mul_one, (hL i).2] using
          (Polynomial.coeff_pow_of_natDegree_le (m := s i) (hL i).1)
      simp [hp, eval_monomial, Finsupp.prod_pow]
    · exact fun i _ => by simpa using Polynomial.natDegree_pow_le_of_le (s i) (hL i).1
  have hsum : S f = ∑ s ∈ f.support, S (monomial s (f.coeff s)) := by
    conv_lhs => rw [f.as_sum, map_sum]
  have hs (s : Fin (n+1) →₀ ℕ) (h : s ∈ f.support) : s.degree ≤ f.totalDegree :=
    Finset.le_sup (f := Finsupp.degree) h
  change (S f).natDegree ≤ _ ∧ (S f).coeff _ = _
  constructor
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun s h => (hdeg s _).trans (hs s h))
  · rw [hsum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s h
    split_ifs with he
    · simpa only [he] using hcoeff s (f.coeff s)
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((hdeg s _).trans_lt (lt_of_le_of_ne (hs s h) he))









end IntegerBoxSieve

end
