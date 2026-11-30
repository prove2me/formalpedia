-- Prove2me | solution 1 for APSCounting893.Main.initial_system_jacobian_nonsingular
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:38:33.83029+00:00
-- url     : https://prove2.me/submissions/132683ca-6927-4167-9746-c858547d8f8e

import Definitions.hex_cb.hex_96.Def_APSCounting893_Main_ResultantHomotopyInitialData
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialAffineLinearForm_eval {n : ℕ} (k : ℚ) (x : Fin n → ℚ) :
    MvPolynomial.eval x (initialAffineLinearForm k)=k^n+∑ j : Fin n,x j*k^j.val := by
  simp only [initialAffineLinearForm,map_add,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _
lemma initialAffineSystemEquation_eval {n : ℕ} (A : Finset ℚ) (x : Fin n → ℚ) :
    MvPolynomial.eval x (initialAffineSystemEquation A)=∏ k ∈ A,(k^n+∑ j : Fin n,x j*k^j.val) := by
  simp only [initialAffineSystemEquation,map_prod,initialAffineLinearForm_eval]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Polynomial
lemma initialSystem_rootPolynomial_degree {n : ℕ} (r : Fin n → ℚ) :
    (∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))).natDegree=n := by
  simpa using Polynomial.natDegree_prod_X_sub_C (Finset.univ : Finset (Fin n)) r
lemma initialSystem_rootPolynomial_eval {n : ℕ} (r : Fin n → ℚ) (k : ℚ) :
    k^n+∑ j : Fin n,(∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))).coeff j.val*k^j.val=
      ∏ i : Fin n,(k-r i) := by
  let p : Polynomial ℚ:=∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))
  have hDeg : p.natDegree=n:=initialSystem_rootPolynomial_degree r
  have hMonic : p.Monic:=Polynomial.monic_prod_X_sub_C r Finset.univ
  have hTop : p.coeff n=1:=by rw [←hDeg];exact hMonic.coeff_natDegree
  have hEval:=Polynomial.eval_eq_sum_range (p:=p) k
  rw [hDeg,Finset.sum_range_succ,hTop,one_mul] at hEval
  have hSum : (∑ j : Fin n,p.coeff j.val*k^j.val)=∑ j ∈ Finset.range n,p.coeff j*k^j := by
    exact Fin.sum_univ_eq_sum_range (fun j=>p.coeff j*k^j) n
  change k^n+∑ j : Fin n,p.coeff j.val*k^j.val=_
  rw [hSum,add_comm,←hEval]
  simp only [p,Polynomial.eval_prod,eval_sub,eval_X,eval_C]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Polynomial
lemma initialSystem_selected_root {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    (r i)^n+∑ j : Fin n,(∏ k : Fin n,(Polynomial.X-Polynomial.C (r k))).coeff j.val*(r i)^j.val=0 := by
  rw [initialSystem_rootPolynomial_eval]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact sub_self _
lemma initialSystem_outside_nonzero {n : ℕ} (r : Fin n → ℚ) (k : ℚ) (hk : ∀ i,k≠r i) :
    k^n+∑ j : Fin n,(∏ i : Fin n,(Polynomial.X-Polynomial.C (r i))).coeff j.val*k^j.val≠0 := by
  rw [initialSystem_rootPolynomial_eval]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (hk i)
lemma initialSystem_block_equations {n : ℕ} (A : Fin n → Finset ℚ) (r : Fin n → ℚ)
    (hr : ∀ i,r i ∈ A i) :
    ∀ i : Fin n,∏ k ∈ A i,
      (k^n+∑ j : Fin n,(∏ l : Fin n,(Polynomial.X-Polynomial.C (r l))).coeff j.val*k^j.val)=0 := by
  intro i
  exact Finset.prod_eq_zero (hr i) (initialSystem_selected_root r i)
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialAffineLinearForm_pderiv {n : ℕ} (k : ℚ) (j : Fin n) :
    MvPolynomial.pderiv j (initialAffineLinearForm k)=MvPolynomial.C (k^j.val) := by
  classical
  simp [initialAffineLinearForm,map_add,map_sum,MvPolynomial.pderiv_C,
    MvPolynomial.pderiv_C_mul,MvPolynomial.pderiv_X,Pi.single_apply]
lemma initialAffineLinearForm_selected_zero {n : ℕ} (r : Fin n → ℚ) (i : Fin n) :
    MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm (r i))=0 := by
  rw [initialAffineLinearForm_eval]
  exact initialSystem_selected_root r i
lemma initialAffineSystemEquation_jacobian_at_root {n : ℕ} (A : Fin n → Finset ℚ)
    (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i) (i j : Fin n) :
    MvPolynomial.eval (initialRootCoordinates r)
      (MvPolynomial.pderiv j (initialAffineSystemEquation (A i)))=
      (∏ k ∈ (A i).erase (r i),MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k))*(r i)^j.val := by
  classical
  have hFactor : initialAffineSystemEquation (n:=n) (A i)=
      initialAffineLinearForm (r i)*(∏ k ∈ (A i).erase (r i),initialAffineLinearForm k) := by
    unfold initialAffineSystemEquation
    exact (Finset.mul_prod_erase _ _ (hr i)).symm
  rw [hFactor,Derivation.leibniz]
  simp only [map_add,map_mul,initialAffineLinearForm_selected_zero,zero_mul,zero_add,
    smul_eq_mul,initialAffineLinearForm_pderiv,MvPolynomial.eval_C,map_prod]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma initialSystem_nonselected_linear_nonzero {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i)
    (i : Fin n) (k : ℚ) (hk : k ∈ (A i).erase (r i)) :
    MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k)≠0 := by
  classical
  have hOutside : ∀ j,k≠r j := by
    intro j hEq
    by_cases hij : i=j
    · subst j
      exact (Finset.mem_erase.mp hk).1 hEq
    · exact (Finset.disjoint_left.mp (hA i j hij)) (Finset.mem_erase.mp hk).2 (hEq.symm ▸ hr j)
  rw [initialAffineLinearForm_eval]
  exact initialSystem_outside_nonzero r k hOutside
lemma initialSystem_jacobian_scale_nonzero {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i) (i : Fin n) :
    (∏ k ∈ (A i).erase (r i),MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k))≠0 := by
  classical
  exact Finset.prod_ne_zero_iff.mpr (fun k hk=>initialSystem_nonselected_linear_nonzero A hA r hr i k hk)
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma initial_system_jacobian_nonsingular_proof {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i) :
    let kappa : Fin n → ℚ:=fun i=>∏ k ∈ (A i).erase (r i),
      MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k)
    let J : Matrix (Fin n) (Fin n) ℚ:=fun i j=>MvPolynomial.eval (initialRootCoordinates r)
      (MvPolynomial.pderiv j (initialAffineSystemEquation (A i)))
    J=Matrix.diagonal kappa*Matrix.vandermonde r ∧ J.det≠0 ∧ J⁻¹*J=1 ∧ J*J⁻¹=1 := by
  classical
  dsimp only
  let kappa : Fin n → ℚ:=fun i=>∏ k ∈ (A i).erase (r i),
    MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k)
  let J : Matrix (Fin n) (Fin n) ℚ:=fun i j=>MvPolynomial.eval (initialRootCoordinates r)
    (MvPolynomial.pderiv j (initialAffineSystemEquation (A i)))
  have hFactor : J=Matrix.diagonal kappa*Matrix.vandermonde r := by
    ext i j
    rw [Matrix.diagonal_mul]
    exact initialAffineSystemEquation_jacobian_at_root A r hr i j
  have hInj : Function.Injective r := by
    intro i j hij
    by_contra hn
    exact (Finset.disjoint_left.mp (hA i j hn)) (hr i) (hij.symm ▸ hr j)
  have hDet : J.det≠0 := by
    rw [hFactor,Matrix.det_mul,Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i hi=>initialSystem_jacobian_scale_nonzero A hA r hr i))
      (Matrix.det_vandermonde_ne_zero_iff.mpr hInj)
  exact ⟨hFactor,hDet,Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hDet),
    Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hDet)⟩
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution {n : ℕ} (A : Fin n → Finset ℚ)
    (hA : ∀ i j,i≠j → Disjoint (A i) (A j)) (r : Fin n → ℚ) (hr : ∀ i,r i ∈ A i) :
    let kappa : Fin n → ℚ:=fun i=>∏ k ∈ (A i).erase (r i),
      MvPolynomial.eval (initialRootCoordinates r) (initialAffineLinearForm k)
    let J : Matrix (Fin n) (Fin n) ℚ:=fun i j=>MvPolynomial.eval (initialRootCoordinates r)
      (MvPolynomial.pderiv j (initialAffineSystemEquation (A i)))
    J=Matrix.diagonal kappa*Matrix.vandermonde r ∧ J.det≠0 ∧ J⁻¹*J=1 ∧ J*J⁻¹=1 := by
  exact initial_system_jacobian_nonsingular_proof A hA r hr
