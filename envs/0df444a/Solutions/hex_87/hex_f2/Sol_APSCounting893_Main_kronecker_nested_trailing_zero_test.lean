-- Prove2me | solution 1 for APSCounting893.Main.kronecker_nested_trailing_zero_test
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:21:44.92957+00:00
-- url     : https://prove2.me/submissions/ab8c627d-0539-4264-8de5-06a50a913f2c

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_9e.hex_ec.Def_APSCounting893_Main_KroneckerPackingData
import Mathlib
import Theorems.hex_93.hex_97.Thm_APSCounting893_Main_kronecker_nested_trailing_specialization
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main

def kroneckerExponent {n : ℕ} (B : ℕ) (e : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n,e i*B^i.val
lemma kroneckerExponent_succ {n : ℕ} (B : ℕ) (e : Fin (n+1) → ℕ) :
    kroneckerExponent B e=e 0+B*kroneckerExponent B (fun i : Fin n=>e i.succ) := by
  unfold kroneckerExponent
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma kroneckerExponent_injective {n : ℕ} (B : ℕ) (hB : 0<B)
    (e f : Fin n → ℕ) (he : ∀ i,e i<B) (hf : ∀ i,f i<B)
    (h : kroneckerExponent B e=kroneckerExponent B f) : e=f := by
  induction n with
  | zero => funext i;exact Fin.elim0 i
  | succ n ih =>
    have he0 : e 0=f 0 := by
      have hh := congrArg (fun z : ℕ=>z%B) h
      simpa only [kroneckerExponent_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (he 0),Nat.mod_eq_of_lt (hf 0)] using hh
    have ht : kroneckerExponent B (fun i : Fin n=>e i.succ)=
        kroneckerExponent B (fun i : Fin n=>f i.succ) := by
      rw [kroneckerExponent_succ,kroneckerExponent_succ,he0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    have hi := ih (fun i=>e i.succ) (fun i=>f i.succ) (fun i=>he i.succ) (fun i=>hf i.succ) ht
    funext i
    refine Fin.cases he0 (fun j=>congrFun hi j) i
lemma kroneckerExponent_lt {n : ℕ} (B : ℕ) (hB : 0<B) (e : Fin n → ℕ)
    (he : ∀ i,e i<B) : kroneckerExponent B e<B^n := by
  induction n with
  | zero => simp [kroneckerExponent]
  | succ n ih =>
    rw [kroneckerExponent_succ,pow_succ]
    have ht := ih (fun i=>e i.succ) (fun i=>he i.succ)
    have hz := he 0
    nlinarith
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial

lemma kroneckerPolynomial_monomial {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (e : Fin n →₀ ℕ) (a : R) :
    kroneckerPolynomial B (MvPolynomial.monomial e a)=
      Polynomial.monomial (kroneckerExponent B e) a := by
  classical
  unfold kroneckerPolynomial
  rw [MvPolynomial.eval₂Hom_monomial]
  have hp : e.prod (fun (i : Fin n) (k : ℕ)=>((Polynomial.X : Polynomial R)^(B^i.val))^k)=
      (Polynomial.X : Polynomial R)^(kroneckerExponent B e) := by
    rw [Finsupp.prod_fintype]
    · simp only [←pow_mul,Finset.prod_pow_eq_pow_sum]
      congr 1
      unfold kroneckerExponent
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.mul_comm]
    · intro i
      simp
  rw [hp,Polynomial.C_mul_X_pow_eq_monomial]

lemma kroneckerPolynomial_coeff {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0<B) (p : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ)
    (hSupport : ∀ f ∈ p.support,∀ i,f i<B) (he : ∀ i,e i<B) :
    (kroneckerPolynomial B p).coeff (kroneckerExponent B e)=p.coeff e := by
  classical
  have hExpand : kroneckerPolynomial B p=∑ f ∈ p.support,
      Polynomial.monomial (kroneckerExponent B f) (p.coeff f) := by
    unfold kroneckerPolynomial
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro f hf
    exact kroneckerPolynomial_monomial B f (p.coeff f)
  rw [hExpand,Polynomial.finsetSum_coeff]
  calc
    _ = (Polynomial.monomial (kroneckerExponent B e) (p.coeff e)).coeff (kroneckerExponent B e) := by
      apply Finset.sum_eq_single e
      · intro f hf hfe
        rw [Polynomial.coeff_monomial]
        have hneq : kroneckerExponent B f≠kroneckerExponent B e := by
          intro hh
          apply hfe
          apply Finsupp.ext
          exact congrFun (kroneckerExponent_injective B hB f e (hSupport f hf) he hh)
        simp only [hneq,ite_false]
      · intro hnot
        simp only [Polynomial.coeff_monomial,ite_true]
        exact not_not.mp (fun hz => hnot (MvPolynomial.mem_support_iff.mpr hz))
    _ = p.coeff e := by simp
end APSCounting893.Main

end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma kronecker_polynomial_nonzero_of_degree_lt {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0<B) (p : MvPolynomial (Fin n) R) (hp : p≠0)
    (hDegree : p.totalDegree<B) : kroneckerPolynomial B p≠0 := by
  classical
  obtain ⟨e,he⟩ := MvPolynomial.support_nonempty.mpr hp
  have hSupp : ∀ f∈p.support,∀ i,f i<B := by
    intro f hf i
    exact ((MvPolynomial.degreeOf_le_iff.mp (MvPolynomial.degreeOf_le_totalDegree p i)) f hf).trans_lt hDegree
  intro hz
  have h := kroneckerPolynomial_coeff B hB p e hSupp (hSupp e he)
  rw [hz,Polynomial.coeff_zero] at h
  exact (MvPolynomial.mem_support_iff.mp he) h.symm
end APSCounting893.Main
end Component_2

section Component_3
namespace APSCounting893.Main
open MvPolynomial
lemma totalDegree_eval₂_bounded_types {K L σ τ : Type} [CommRing K] [CommRing L] [Fintype σ]
    (f : K →+* L) (g : σ → MvPolynomial τ L) (D : ℕ)
    (hg : ∀ i,(g i).totalDegree ≤ D) (p : MvPolynomial σ K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ D*p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp,Function.comp_apply,totalDegree_C,zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  rw [←Finset.sum_mul]
  simpa [Finsupp.sum_fintype,Nat.mul_comm] using Nat.mul_le_mul_right D (le_totalDegree he)

end APSCounting893.Main
end Component_3

section Component_4

set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_zero {K : Type} [CommRing K] {n : ℕ} (v : Fin n) (k : ℕ) :
    coefficientIn v k (0 : MvPolynomial (Fin n) K) = 0 := by
  simp [coefficientIn]

lemma coefficientIn_monomial {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (e : Fin n →₀ ℕ) (a : K) :
    coefficientIn v k (monomial e a) =
      if e v = k then monomial (e - Finsupp.single v k) a else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, coefficientIn_zero]
  · simp [coefficientIn, support_monomial, ha]

lemma coefficientIn_add {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v k (p + q) = coefficientIn v k p + coefficientIn v k q := by
  classical
  change Finsupp.sum (AddMonoidAlgebra.coeff (p + q))
    (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) =
    Finsupp.sum (AddMonoidAlgebra.coeff p)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) +
    Finsupp.sum (AddMonoidAlgebra.coeff q)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0)
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index
  · intro e; split_ifs <;> simp
  · intro e a b; split_ifs <;> simp

lemma coefficientIn_sum {K : Type} [CommRing K] {n : ℕ} {ι : Type}
    (v : Fin n) (k : ℕ) (s : Finset ι) (p : ι → MvPolynomial (Fin n) K) :
    coefficientIn v k (∑ i ∈ s, p i) = ∑ i ∈ s, coefficientIn v k (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientIn_zero]
  | @insert i s hi ih => simp [hi, coefficientIn_add, ih]

lemma coefficientIn_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (coefficientIn v k p).coeff e =
      if e v = 0 then p.coeff (e + Finsupp.single v k) else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [coefficientIn_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial d a =>
    rw [coefficientIn_monomial]
    by_cases hd : d v = k
    · rw [if_pos hd]
      by_cases he : e v = 0
      · rw [if_pos he, coeff_monomial, coeff_monomial]
        have hle : Finsupp.single v k ≤ d := Finsupp.single_le_iff.mpr hd.ge
        have hi : d - Finsupp.single v k = e ↔ d = e + Finsupp.single v k := by
          constructor
          · intro h; rw [← h, tsub_add_cancel_of_le hle]
          · intro h; simp [h]
        simp only [hi]
      · rw [if_neg he, coeff_monomial]
        have hi : d - Finsupp.single v k ≠ e := by
          intro h
          have := congrArg (fun f : Fin n →₀ ℕ => f v) h
          simp [Finsupp.tsub_apply, hd] at this
          exact he this.symm
        simp [hi]
    · rw [if_neg hd, coeff_zero]
      split_ifs with he
      · rw [coeff_monomial]
        have hi : d ≠ e + Finsupp.single v k := by
          intro h; apply hd
          simpa [he] using congrArg (fun f : Fin n →₀ ℕ => f v) h
        simp [hi]
      · rfl

lemma coefficientIn_ne_zero_iff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k p ≠ 0 ↔ ∃ e ∈ p.support, e v = k := by
  classical
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_coeff_ne_zero h
    rw [coefficientIn_coeff] at he
    split_ifs at he with hv
    · refine ⟨e + Finsupp.single v k, mem_support_iff.mpr he, ?_⟩
      simp [hv]
    · exact (he rfl).elim
  · rintro ⟨e, he, hv⟩ h
    have ha : (e - Finsupp.single v k) v = 0 := by simp [Finsupp.tsub_apply, hv]
    have hb : e - Finsupp.single v k + Finsupp.single v k = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv.ge)
    have := congrArg (coeff (e - Finsupp.single v k)) h
    simpa [coefficientIn_coeff, ha, hb, mem_support_iff.mp he] using this

lemma trailingCoefficient_ne_zero {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    trailingCoefficient v p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := support_nonempty.mpr hp
  rw [trailingCoefficient, dif_pos hs, coefficientIn_ne_zero_iff]
  exact Finset.mem_image.mp (Finset.min'_mem _ (hs.image _))

lemma coefficientIn_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    (coefficientIn v k p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [coefficientIn_coeff] at hc
  split_ifs at hc with hv
  · have hd := le_totalDegree (mem_support_iff.mpr hc)
    have hadd : (e + Finsupp.single v k).sum (fun _ a => a) =
        e.sum (fun _ a => a) + k := by
      simp [Finsupp.sum_add_index']
    rw [hadd] at hd
    exact (Nat.le_add_right _ _).trans hd
  · exact (hc rfl).elim

lemma trailingCoefficient_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    (trailingCoefficient v p).totalDegree ≤ p.totalDegree := by
  classical
  unfold trailingCoefficient
  split_ifs
  · exact coefficientIn_totalDegree_le ..
  · simp


end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma nested_trailing_degree_for_kronecker {R : Type} [CommRing R] {n : ℕ}
    (order : List (Fin n)) (p : MvPolynomial (Fin n) R) :
    (nestedTrailing order p).totalDegree≤p.totalDegree := by
  induction order generalizing p with
  | nil => exact le_rfl
  | cons i order ih => exact (ih (trailingCoefficient i p)).trans (trailingCoefficient_totalDegree_le i p)
lemma kronecker_nested_trailing_zero_test_proof
    (K : Type) [Field K] [Infinite K] (s k D B : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) K) (hR : R≠0) (hD : R.totalDegree≤D)
    (hB : D<B) :
    let chi : MvPolynomial (Fin (s+(k+1))) K →+* MvPolynomial (Fin (k+1)) (Polynomial K) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
        (Fin.addCases (fun i : Fin s => MvPolynomial.C (Polynomial.X^(B^i.val))) MvPolynomial.X)
    MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial K))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc)) (chi R))=0 ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R)=0 := by
  classical
  dsimp only
  let chi : MvPolynomial (Fin (s+(k+1))) K →+* MvPolynomial (Fin (k+1)) (Polynomial K) :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
      (Fin.addCases (fun i : Fin s => MvPolynomial.C (Polynomial.X^(B^i.val))) MvPolynomial.X)
  let freeze : MvPolynomial (Fin (s+(k+1))) K →+* MvPolynomial (Fin s) K :=
    MvPolynomial.eval₂Hom MvPolynomial.C (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0))
  let kron : MvPolynomial (Fin s) K →+* Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X^(B^i.val))
  have hComm : (MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial K))).comp chi=kron.comp freeze := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [chi,freeze,kron]
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [chi,freeze,kron]
  let P := nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R
  have hFreezeDegree : (freeze P).totalDegree≤D := by
    let v : Fin (s+(k+1)) → MvPolynomial (Fin s) K :=
      Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0)
    have hVars : ∀ i,(v i).totalDegree≤1 := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [v]
    have h := totalDegree_eval₂_bounded_types (RingHom.id K) v 1 hVars P
    have hFreeze : (freeze P).totalDegree≤P.totalDegree := by
      simpa only [freeze,v,RingHom.comp_id,one_mul] using h
    exact hFreeze.trans ((nested_trailing_degree_for_kronecker _ R).trans hD)
  have hTC := kronecker_nested_trailing_specialization K s k D B R hR hD hB
  change MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial K))
      (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc)) (chi R))=0 ↔ freeze P=0
  rw [←hTC]
  have hEval : MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial K)) (chi P)=kron (freeze P) :=
    congrArg (fun f : MvPolynomial (Fin (s+(k+1))) K →+* Polynomial K => f P) hComm
  rw [hEval]
  constructor
  · intro hZero
    by_contra hNonzero
    exact kronecker_polynomial_nonzero_of_degree_lt B (by omega) (freeze P) hNonzero
      (hFreezeDegree.trans_lt hB) hZero
  · intro hZero
    rw [hZero,map_zero]
end APSCounting893.Main
end Component_5

open APSCounting893.Main
theorem solution
    (K : Type) [Field K] [Infinite K] (s k D B : ℕ)
    (R : MvPolynomial (Fin (s+(k+1))) K) (hR : R≠0) (hD : R.totalDegree≤D)
    (hB : D<B) :
    let chi : MvPolynomial (Fin (s+(k+1))) K →+* MvPolynomial (Fin (k+1)) (Polynomial K) :=
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp Polynomial.C)
        (Fin.addCases (fun i : Fin s => MvPolynomial.C (Polynomial.X^(B^i.val))) MvPolynomial.X)
    MvPolynomial.eval (fun _ : Fin (k+1) => (0:Polynomial K))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc)) (chi R))=0 ↔
      MvPolynomial.eval₂Hom MvPolynomial.C
        (Fin.addCases MvPolynomial.X (fun _ : Fin (k+1) => 0))
        (nestedTrailing (List.ofFn (fun i : Fin k => i.castSucc.natAdd s)) R)=0 := by
  exact kronecker_nested_trailing_zero_test_proof K s k D B R hR hD hB

