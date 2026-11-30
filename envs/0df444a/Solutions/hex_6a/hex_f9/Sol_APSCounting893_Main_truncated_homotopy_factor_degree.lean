-- Prove2me | solution 1 for APSCounting893.Main.truncated_homotopy_factor_degree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:06:52.08115+00:00
-- url     : https://prove2.me/submissions/73979476-368b-4c8a-9140-b6a13397493b

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PowerSeries.Trunc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma polynomial_substitution_natDegree {R : Type} [CommRing R] {n : ℕ}
    (f : Fin n → Polynomial R) (D : ℕ) (hD : ∀ i,(f i).natDegree ≤ D)
    (p : MvPolynomial (Fin n) R) :
    (MvPolynomial.eval₂Hom Polynomial.C f p).natDegree ≤ D*p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro e he
  rw [MvPolynomial.eval₂Hom_monomial]
  apply Polynomial.natDegree_mul_le.trans
  simp only [Polynomial.natDegree_C,zero_add]
  rw [Finsupp.prod_pow]
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _=>
    (Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left _ (hD i))))
  rw [←Finset.sum_mul]
  simpa [Finsupp.sum_fintype,Nat.mul_comm] using Nat.mul_le_mul_right D (MvPolynomial.le_totalDegree he)
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma truncated_homotopy_factor_degree_proof {R : Type} [CommRing R] {n : ℕ}
    (U V : MvPolynomial (Fin n) R) (rho : Fin n → PowerSeries R) (M d : ℕ)
    (hU : U.totalDegree ≤ d) (hV : V.totalDegree ≤ d) :
    (MvPolynomial.eval (fun i=>PowerSeries.trunc (M+1) (rho i))
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C U+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C V)).natDegree ≤ M*d+1 := by
  classical
  let f : Fin n → Polynomial R:=fun i=>PowerSeries.trunc (M+1) (rho i)
  have hf : ∀ i,(f i).natDegree ≤ M:=fun i=>Nat.le_of_lt_succ (PowerSeries.natDegree_trunc_lt (rho i) M)
  have hEval (p : MvPolynomial (Fin n) R) (hp : p.totalDegree ≤ d) :
      (MvPolynomial.eval f (MvPolynomial.map Polynomial.C p)).natDegree ≤ M*d := by
    have hh:=polynomial_substitution_natDegree f M hf p
    change (MvPolynomial.eval₂ Polynomial.C f p).natDegree ≤ M*p.totalDegree at hh
    rw [MvPolynomial.eval₂_eq_eval_map] at hh
    exact hh.trans (Nat.mul_le_mul_left M hp)
  change (MvPolynomial.eval f
    ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C U+
      MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C V)).natDegree ≤ M*d+1
  rw [map_add,map_mul,map_mul,map_sub,map_one,MvPolynomial.eval_C]
  apply Polynomial.natDegree_add_le_of_degree_le
  · have hComplement : (1-(Polynomial.X : Polynomial R)).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) Polynomial.natDegree_X_le)
    exact Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add hComplement (hEval U hU)).trans_eq (Nat.add_comm _ _))
  · exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_X_le (hEval V hV)) |>.trans_eq (Nat.add_comm _ _)
end APSCounting893.Main
end Component_1

open APSCounting893.Main
theorem solution {R : Type} [CommRing R] {n : ℕ}
    (U V : MvPolynomial (Fin n) R) (rho : Fin n → PowerSeries R) (M d : ℕ)
    (hU : U.totalDegree ≤ d) (hV : V.totalDegree ≤ d) :
    (MvPolynomial.eval (fun i=>PowerSeries.trunc (M+1) (rho i))
      ((1-MvPolynomial.C Polynomial.X)*MvPolynomial.map Polynomial.C U+
        MvPolynomial.C Polynomial.X*MvPolynomial.map Polynomial.C V)).natDegree ≤ M*d+1 := by
  exact truncated_homotopy_factor_degree_proof U V rho M d hU hV
