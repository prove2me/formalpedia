-- Prove2me | solution 1 for APSCounting893.Main.kronecker_substitution_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:55:10.964455+00:00
-- url     : https://prove2.me/submissions/df32d994-23bd-4013-96c4-664ef4d7e855

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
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

noncomputable def kroneckerPolynomial {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (p : MvPolynomial (Fin n) R) : Polynomial R :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i=>Polynomial.X^(B^i.val)) p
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

open APSCounting893.Main
theorem solution {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0<B) (p : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ)
    (hSupport : ∀ f ∈ p.support,∀ i,f i<B) (he : ∀ i,e i<B) :
    (MvPolynomial.eval₂Hom Polynomial.C (fun i : Fin n=>(Polynomial.X : Polynomial R)^(B^i.val)) p).coeff
      (∑ i : Fin n,e i*B^i.val)=p.coeff e := by
  exact kroneckerPolynomial_coeff B hB p e hSupport he
