-- Prove2me | solution 1 for APSCounting893.Main.compatible_resultant_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:03:30.61273+00:00
-- url     : https://prove2.me/submissions/9423f8c4-fb60-4e4d-b617-5605202834f3

import Mathlib.Algebra.BigOperators.Intervals
import Theorems.hex_f9.hex_5a.Thm_APSCounting893_Main_universal_resultant_coordinate_power
import Theorems.hex_bd.hex_ce.Thm_APSCounting893_Main_universal_resultant_poisson_block
import Theorems.hex_72.hex_3d.Thm_APSCounting893_Main_universal_resultant_single_form
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
lemma simple_poisson_formula
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {n : ℕ}
    (d : Fin n → ℕ) (b : ℕ) (hn : 0 < n) (hd : ∀ i,0 < d i) (hb : 0 < b)
    (F : Fin n → MvPolynomial (Fin (n+1)) K) (hF : ∀ i,(F i).IsHomogeneous (d i))
    (P : Finset (Fin (n+1) → K)) (hCard : P.card=∏ i : Fin n,d i)
    (hP : ∀ p ∈ P,p (Fin.last n)=1 ∧ ∀ i : Fin n,MvPolynomial.eval p (F i)=0)
    (phi : MvPolynomial (Fin (n+1)) K) (hPhi : phi.IsHomogeneous b) :
    homogeneousResultant (Fin.lastCases b d) (Fin.lastCases phi F)=
      (homogeneousResultant d
        (fun i=>MvPolynomial.killCompl (Fin.castSucc_injective n) (F i)))^b*
          ∏ p ∈ P,MvPolynomial.eval p phi := by
  classical
  let D : Fin (n+1) → ℕ:=Fin.lastCases b d
  let full : Fin (n+1) → MvPolynomial (Fin (n+1)) K:=Fin.lastCases phi F
  have hD : ∀ i,0 < D i := by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simpa only [D,Fin.lastCases_last] using hb
    · simpa only [D,Fin.lastCases_castSucc] using hd j
  have hOther : ∀ j,j≠Fin.last n → (full j).IsHomogeneous (D j) := by
    intro j
    refine Fin.lastCases ?_ (fun i=>?_) j
    · intro h
      exact (h rfl).elim
    · intro h
      simpa only [full,D,Fin.lastCases_castSucc] using hF i
  have hProd : (∏ j ∈ Finset.univ.erase (Fin.last n),D j)=∏ i : Fin n,d i := by
    apply Nat.eq_of_mul_eq_mul_right hb
    have h:=Finset.prod_erase_mul (Finset.univ : Finset (Fin (n+1))) D (Finset.mem_univ (Fin.last n))
    rw [Fin.prod_univ_castSucc] at h
    simpa only [D,Fin.lastCases_last,Fin.lastCases_castSucc] using h
  have hPoints : ∀ p ∈ P,p (Fin.last n)=1 ∧
      ∀ j,j≠Fin.last n → MvPolynomial.eval p (full j)=0 := by
    intro p hp
    refine ⟨(hP p hp).1,?_⟩
    intro j
    refine Fin.lastCases ?_ (fun i=>?_) j
    · intro h
      exact (h rfl).elim
    · intro h
      simpa only [full,Fin.lastCases_castSucc] using (hP p hp).2 i
  have hPhi' : phi.IsHomogeneous (D (Fin.last n)) := by
    simpa only [D,Fin.lastCases_last] using hPhi
  have h:=universal_resultant_poisson_block D hD (Fin.last n) full hOther
    P (hCard.trans hProd.symm) hPoints phi hPhi'
  have hFirst : Function.update full (Fin.last n) phi=full := by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [full,Function.update_self,Fin.lastCases_last]
    · simp only [Function.update_of_ne (Fin.castSucc_ne_last _)]
  have hSecond : Function.update full (Fin.last n) (MvPolynomial.X (Fin.last n)^D (Fin.last n))=
      Fin.lastCases (MvPolynomial.X (Fin.last n)^b) F := by
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · simp only [Function.update_self,D,Fin.lastCases_last]
    · simp only [Function.update_of_ne (Fin.castSucc_ne_last _),full,Fin.lastCases_castSucc]
  rw [hFirst,hSecond,universal_resultant_coordinate_power d b hn hd hb F hF] at h
  exact h
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
lemma finite_power_product_recursion {M : Type} [CommMonoid M]
    (A B : ℕ → M) (d : ℕ → ℕ) (N : ℕ)
    (hRec : ∀ k,k < N → A (k+1)=A k^d (k+1)*B (k+1)) :
    A N=A 0^(∏ k ∈ Finset.range N,d (k+1))*
      ∏ j ∈ Finset.range N,B (j+1)^(∏ k ∈ Finset.Ico (j+2) (N+1),d k) := by
  classical
  induction N with
  | zero => simp
  | succ N ih =>
    have hProd :
        (∏ j ∈ Finset.range N,B (j+1)^(∏ k ∈ Finset.Ico (j+2) (N+2),d k))=
        (∏ j ∈ Finset.range N,B (j+1)^(∏ k ∈ Finset.Ico (j+2) (N+1),d k))^d (N+1) := by
      rw [←Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro j hj
      have hj' : j < N:=Finset.mem_range.mp hj
      rw [Finset.prod_Ico_succ_top (by omega : j+2 ≤ N+1)]
      rw [pow_mul]
    rw [hRec N (by omega),ih (fun k hk=>hRec k (by omega)),mul_pow]
    simp only [Finset.prod_range_succ,Finset.Ico_self,Finset.prod_empty,pow_one]
    rw [←pow_mul,hProd]
    ac_rfl
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
lemma compatible_resultant_product_proof
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (d : ℕ → ℕ) (N : ℕ)
    (H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) K)
    (P : (j : ℕ) → Finset (Fin (j+1) → K))
    (hd : ∀ i,i ≤ N → 0 < d i)
    (hHom : ∀ j,j ≤ N → ∀ i,(H j i).IsHomogeneous (d i.val))
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (H (j+1) i.castSucc)=H j i)
    (hCard : ∀ j,j < N → (P (j+1)).card=∏ i : Fin (j+1),d i.val)
    (hRoots : ∀ j,j < N → ∀ p ∈ P (j+1),
      p (Fin.last (j+1))=1 ∧ ∀ i : Fin (j+1),MvPolynomial.eval p (H (j+1) i.castSucc)=0) :
    homogeneousResultant (fun i : Fin (N+1)=>d i.val) (H N)=
      (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^(∏ k ∈ Finset.range N,d (k+1))*
        ∏ j ∈ Finset.range N,
          (∏ p ∈ P (j+1),MvPolynomial.eval p (H (j+1) (Fin.last (j+1))))^
            (∏ k ∈ Finset.Ico (j+2) (N+1),d k) := by
  classical
  let A : ℕ → K:=fun j=>homogeneousResultant (fun i : Fin (j+1)=>d i.val) (H j)
  let B : ℕ → K:=fun j=>∏ p ∈ P j,MvPolynomial.eval p (H j (Fin.last j))
  have hRec : ∀ j,j < N → A (j+1)=A j^d (j+1)*B (j+1) := by
    intro j hj
    let degrees : Fin (j+1) → ℕ:=fun i=>d i.val
    let forms : Fin (j+1) → MvPolynomial (Fin (j+1+1)) K:=fun i=>H (j+1) i.castSucc
    have hDegrees : ∀ i,0 < degrees i := by
      intro i
      exact hd i.val (by have hi:=i.isLt;omega)
    have hForms : ∀ i,(forms i).IsHomogeneous (degrees i) := by
      intro i
      exact hHom (j+1) (by omega) i.castSucc
    have hPhi : (H (j+1) (Fin.last (j+1))).IsHomogeneous (d (j+1)) := by
      simpa only [Fin.val_last] using hHom (j+1) (by omega) (Fin.last (j+1))
    have hStep:=simple_poisson_formula degrees (d (j+1)) (by omega) hDegrees
      (hd (j+1) (by omega)) forms hForms (P (j+1)) (hCard j hj) (hRoots j hj)
      (H (j+1) (Fin.last (j+1))) hPhi
    have hD : Fin.lastCases (d (j+1)) degrees=(fun i : Fin (j+1+1)=>d i.val) := by
      funext i
      refine Fin.lastCases ?_ (fun k=>?_) i
      · simp only [Fin.lastCases_last,Fin.val_last]
      · simp only [Fin.lastCases_castSucc,Fin.val_castSucc,degrees]
    have hS : Fin.lastCases (H (j+1) (Fin.last (j+1))) forms=H (j+1) := by
      funext i
      refine Fin.lastCases ?_ (fun k=>?_) i
      · simp only [Fin.lastCases_last]
      · simp only [Fin.lastCases_castSucc,forms]
    have hR : (fun i : Fin (j+1)=>MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (forms i))=H j := by
      funext i
      exact hRestrict j hj i
    rw [hD,hS,hR] at hStep
    exact hStep
  have hBase : A 0=MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0) := by
    have hD : (fun i : Fin 1=>d i.val)=(fun _ : Fin 1=>d 0) := by
      funext i
      have hi : i=0:=Subsingleton.elim i 0
      subst i
      rfl
    have hS : H 0=(fun _ : Fin 1=>H 0 0) := by
      funext i
      have hi : i=0 := by apply Fin.ext;have h:=i.isLt;omega
      exact congrArg (H 0) hi
    change homogeneousResultant (fun i : Fin 1=>d i.val) (H 0)=_
    rw [hD,hS]
    exact universal_resultant_single_form (d 0) (hd 0 (by omega)) (H 0 0)
      (hHom 0 (by omega) 0)
  have h:=finite_power_product_recursion A B d N hRec
  rw [hBase] at h
  exact h
end APSCounting893.Main
end Component_2

open APSCounting893.Main
theorem solution
    {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    (d : ℕ → ℕ) (N : ℕ)
    (H : (j : ℕ) → Fin (j+1) → MvPolynomial (Fin (j+1)) K)
    (P : (j : ℕ) → Finset (Fin (j+1) → K))
    (hd : ∀ i,i ≤ N → 0 < d i)
    (hHom : ∀ j,j ≤ N → ∀ i,(H j i).IsHomogeneous (d i.val))
    (hRestrict : ∀ j,j < N → ∀ i : Fin (j+1),
      MvPolynomial.killCompl (Fin.castSucc_injective (j+1)) (H (j+1) i.castSucc)=H j i)
    (hCard : ∀ j,j < N → (P (j+1)).card=∏ i : Fin (j+1),d i.val)
    (hRoots : ∀ j,j < N → ∀ p ∈ P (j+1),
      p (Fin.last (j+1))=1 ∧ ∀ i : Fin (j+1),MvPolynomial.eval p (H (j+1) i.castSucc)=0) :
    homogeneousResultant (fun i : Fin (N+1)=>d i.val) (H N)=
      (MvPolynomial.eval (fun _ : Fin 1=>1) (H 0 0))^(∏ k ∈ Finset.range N,d (k+1))*
        ∏ j ∈ Finset.range N,
          (∏ p ∈ P (j+1),MvPolynomial.eval p (H (j+1) (Fin.last (j+1))))^
            (∏ k ∈ Finset.Ico (j+2) (N+1),d k) := by
  exact compatible_resultant_product_proof d N H P hd hHom hRestrict hCard hRoots
