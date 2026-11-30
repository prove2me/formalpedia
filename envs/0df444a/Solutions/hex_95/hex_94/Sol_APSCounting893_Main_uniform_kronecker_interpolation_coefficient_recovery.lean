-- Prove2me | solution 1 for APSCounting893.Main.uniform_kronecker_interpolation_coefficient_recovery
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T21:47:54.329147+00:00
-- url     : https://prove2.me/submissions/958a2b49-ef11-4b58-bc96-dbced2d12862

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_9e.hex_ec.Def_APSCounting893_Main_KroneckerPackingData
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic
import Theorems.hex_e3.hex_88.Thm_APSCounting893_Main_uniform_interpolation_weight_access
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
lemma kroneckerExponent_injective {n : ℕ} (B : ℕ) (hB : 0 < B)
    (e f : Fin n → ℕ) (he : ∀ i,e i < B) (hf : ∀ i,f i < B)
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
lemma kroneckerExponent_lt {n : ℕ} (B : ℕ) (hB : 0 < B) (e : Fin n → ℕ)
    (he : ∀ i,e i < B) : kroneckerExponent B e < B^n := by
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
    (B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ)
    (hSupport : ∀ f ∈ p.support,∀ i,f i < B) (he : ∀ i,e i < B) :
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
namespace APSCounting893.Main

lemma kroneckerPolynomial_degree_lt {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) R)
    (hSupport : ∀ f ∈ p.support,∀ i,f i < B) :
    (kroneckerPolynomial B p).degree < (B^n : ℕ) := by
  classical
  unfold kroneckerPolynomial
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply (Polynomial.degree_sum_le _ _).trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe (B^n))).mpr
  intro f hf
  change (kroneckerPolynomial B (MvPolynomial.monomial f (p.coeff f))).degree < _
  rw [kroneckerPolynomial_monomial]
  exact (Polynomial.degree_monomial_le (kroneckerExponent B f) (p.coeff f)).trans_lt (by
    exact WithBot.coe_lt_coe.mpr (kroneckerExponent_lt B hB f (hSupport f hf)))
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
lemma kroneckerPolynomial_eval {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (p : MvPolynomial (Fin n) R) (z : R) :
    (kroneckerPolynomial B p).eval z=MvPolynomial.eval (fun i=>z^(B^i.val)) p := by
  unfold kroneckerPolynomial
  change (Polynomial.evalRingHom z) ((MvPolynomial.eval₂Hom Polynomial.C
    (fun i=>Polynomial.X^(B^i.val))) p)=_
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (Polynomial.evalRingHom z).comp Polynomial.C=RingHom.id R := by
    ext a
    simp [Polynomial.coe_evalRingHom]
  rw [hC]
  simp only [map_pow,Polynomial.coe_evalRingHom,Polynomial.eval_X]
  rfl
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
lemma lagrange_integer_grid_coefficient (p : Polynomial ℚ) (d : ℕ) (hDegree : p.natDegree ≤ d) (e : ℕ) :
    p.coeff e=∑ i : Fin (d+1),p.eval ((i.val : ℚ)+1)*
      (Lagrange.basis Finset.univ (fun j : Fin (d+1)=>(j.val+1 : ℚ)) i).coeff e := by
  have hInj : Function.Injective (fun j : Fin (d+1)=>((j.val : ℚ)+1)) := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (add_right_cancel h)
  have hDeg : p.degree < ((Finset.univ : Finset (Fin (d+1))).card : WithBot ℕ) := by
    apply lt_of_le_of_lt (Polynomial.degree_le_natDegree)
    simp only [Finset.card_univ,Fintype.card_fin]
    exact_mod_cast (Nat.lt_succ_of_le hDegree)
  have hh:=congrArg (fun q : Polynomial ℚ=>q.coeff e) (Lagrange.eq_interpolate (s:=Finset.univ) hInj.injOn hDeg)
  simpa only [Lagrange.interpolate_apply,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul] using hh
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def integerGridBasisCoefficient (d a e : ℕ) : ℚ:=
  (Lagrange.basis Finset.univ (fun i : Fin (d+1)=>(i.val : ℚ)+1)
    ⟨a%(d+1),Nat.mod_lt _ (Nat.zero_lt_succ d)⟩).coeff e
lemma interpolation_grid_coefficient_recovery :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 14403 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ (d : ℕ) (p : Polynomial ℚ),p.natDegree ≤ d →
        ∀ e,p.coeff e=∑ i : Fin (d+1),p.eval ((i.val : ℚ)+1)*
          (rho (frame (frame d.bits++i.val.bits)++e.bits)).value := by
  obtain ⟨rho,C,E,hBits,hPos,hHeight,hValue⟩:=uniform_interpolation_weight_access
  refine ⟨rho,C,E,hBits,hPos,hHeight,?_⟩
  intro d p hDegree e
  rw [lagrange_integer_grid_coefficient p d hDegree e]
  apply Finset.sum_congr rfl
  intro i hi
  apply congrArg (fun q : ℚ=>p.eval ((i.val : ℚ)+1)*q)
  have hh:=hValue (frame (frame d.bits++i.val.bits)++e.bits)
  change (rho (frame (frame d.bits++i.val.bits)++e.bits)).value=
    integerGridBasisCoefficient (ofBits (unframe (unframe (frame (frame d.bits++i.val.bits)++e.bits))))
      (ofBits (dropFrame (unframe (frame (frame d.bits++i.val.bits)++e.bits))))
      (ofBits (dropFrame (frame (frame d.bits++i.val.bits)++e.bits))) at hh
  simp only [unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] at hh
  rw [hh]
  unfold integerGridBasisCoefficient
  have hi' : (⟨i.val%(d+1),Nat.mod_lt _ (Nat.zero_lt_succ d)⟩ : Fin (d+1))=i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [hi']

end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma kronecker_interpolation_recovery :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 14403 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ (n B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) ℚ)
        (hSupport : ∀ f ∈ p.support,∀ i,f i < B)
        (e : Fin n →₀ ℕ) (he : ∀ i,e i < B),
        p.coeff e=∑ a : Fin (B^n+1),
          MvPolynomial.eval (fun i : Fin n=>((a.val : ℚ)+1)^(B^i.val)) p*
            (rho (frame (frame (B^n).bits++a.val.bits)++
              (kroneckerExponent B e).bits)).value := by
  obtain ⟨rho,C,E,hBits,hPos,hHeight,hValue⟩:=interpolation_grid_coefficient_recovery
  refine ⟨rho,C,E,hBits,hPos,hHeight,?_⟩
  intro n B hB p hSupport e he
  have hDegree : (kroneckerPolynomial B p).natDegree ≤ B^n :=
    Polynomial.natDegree_le_iff_degree_le.mpr (kroneckerPolynomial_degree_lt B hB p hSupport).le
  have h:=hValue (B^n) (kroneckerPolynomial B p) hDegree (kroneckerExponent B e)
  rw [kroneckerPolynomial_coeff B hB p e hSupport he] at h
  simpa only [kroneckerPolynomial_eval] using h
end APSCounting893.Main
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma uniform_kronecker_interpolation_coefficient_recovery_proof :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 14403 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ (n B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) ℚ)
        (hSupport : ∀ f ∈ p.support,∀ i,f i < B)
        (e : Fin n →₀ ℕ) (he : ∀ i,e i < B),
        p.coeff e=∑ a : Fin (B^n+1),
          MvPolynomial.eval (fun i : Fin n=>((a.val : ℚ)+1)^(B^i.val)) p*
            (rho (frame (frame (B^n).bits++a.val.bits)++
              (∑ i : Fin n,e i*B^i.val).bits)).value := by
  exact kronecker_interpolation_recovery
end APSCounting893.Main
end Component_7

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ (rho : Word → RationalPair) (C E : ℕ),
      AtCHLevel 14403 (RationalOutputBitLanguage rho) ∧
      (∀ x,0 < (rho x).2) ∧
      (∀ x,(rho x).1.natAbs.bits.length ≤ 2^polyBound C E x.length ∧
        (rho x).2.bits.length ≤ 2^polyBound C E x.length) ∧
      ∀ (n B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) ℚ)
        (hSupport : ∀ f ∈ p.support,∀ i,f i < B)
        (e : Fin n →₀ ℕ) (he : ∀ i,e i < B),
        p.coeff e=∑ a : Fin (B^n+1),
          MvPolynomial.eval (fun i : Fin n=>((a.val : ℚ)+1)^(B^i.val)) p*
            (rho (frame (frame (B^n).bits++a.val.bits)++
              (∑ i : Fin n,e i*B^i.val).bits)).value := by
  exact uniform_kronecker_interpolation_coefficient_recovery_proof
