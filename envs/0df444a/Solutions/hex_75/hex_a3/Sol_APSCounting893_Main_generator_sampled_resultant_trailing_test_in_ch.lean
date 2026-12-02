-- Prove2me | solution 1 for APSCounting893.Main.generator_sampled_resultant_trailing_test_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T09:43:30.64015+00:00
-- url     : https://prove2.me/submissions/a3d539d9-073e-4817-86e9-c74b5353fcce

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_0e.hex_67.Def_APSCounting893_Main_CoefficientLanguages
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_d0.hex_fd.Def_APSCounting893_Main_ExtendedCRTQueryEncoding
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Definitions.hex_9d.hex_93.Def_APSCounting893_Main_SampledResultant
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_3a.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Frame_Basic
import Mathlib
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Finsupp.Fin
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_a5.hex_85.Thm_APSCounting893_Main_circuit_formal_degree_metadata
import Theorems.hex_6d.hex_51.Thm_APSCounting893_Main_counting_hierarchy_intersection
import Theorems.hex_4d.hex_7a.Thm_APSCounting893_Main_finite_extension_resultant_coefficient_zero_in_ch
import Theorems.hex_4c.hex_7e.Thm_APSCounting893_Main_generator_basis_auxiliary_form_degree
import Theorems.hex_25.hex_c4.Thm_APSCounting893_Main_generator_sampled_input_grid_values
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_39.hex_44.Thm_APSCounting893_Main_native_sampled_circuit_input_data
import Theorems.hex_39.hex_8d.Thm_APSCounting893_Main_normalized_resultant_foundation
import Theorems.hex_04.hex_ff.Thm_APSCounting893_Main_promised_coefficient_trailing_test_in_ch
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_df.hex_df.Thm_ResultantVNP_lemma_2_2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma option_right_monomial {R σ:Type} [CommSemiring R] (m:Option σ →₀ ℕ) (r:R) :
    optionEquivRight R σ (monomial m r)=monomial m.some (Polynomial.monomial (m none) r) := by
  rw [optionEquivRight_apply,aeval_monomial,Finsupp.prod_option_index]
  · rw [MvPolynomial.monomial_eq,←Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.algebraMap_apply,MvPolynomial.algebraMap_eq,Option.elim_none,
      Option.elim_some,map_mul,mul_assoc]
    simp only [mul_comm,map_finsuppProd,map_pow]
    rfl
  · simp
  · intros;rw [pow_add]
lemma option_right_coefficient {R σ:Type} [CommSemiring R]
    (n:Option σ →₀ ℕ) (P:MvPolynomial (Option σ) R) :
    ((optionEquivRight R σ P).coeff n.some).coeff (n none)=P.coeff n := by
  induction P using MvPolynomial.induction_on' generalizing n with
  | monomial m r=>
    classical
    rw [option_right_monomial]
    simp only [MvPolynomial.coeff_monomial,Polynomial.coeff_monomial,apply_ite,Polynomial.coeff_zero]
    by_cases hm:m=n
    · simp [hm]
    · rw [if_neg hm]
      by_cases hSome:m.some=n.some
      · rw [if_pos hSome,Polynomial.coeff_monomial]
        have hNone:m none≠n none := by
          intro hNone
          apply hm
          apply Finsupp.ext
          intro i
          cases i with
          | none=>exact hNone
          | some i=>exact congrArg (fun e:σ →₀ ℕ=>e i) hSome
        simp only [hNone,ite_false]
      · rw [if_neg hSome,Polynomial.coeff_zero]
  | add P Q hP hQ=>
    simp only [map_add,MvPolynomial.coeff_add,Polynomial.coeff_add,hP,hQ]
lemma option_right_coefficient_aux {R σ:Type} [CommSemiring R]
    (e:σ →₀ ℕ) (P:MvPolynomial (Option σ) R) (k:ℕ) :
    ((optionEquivRight R σ P).coeff e).coeff k=P.coeff (e.optionElim k) := by
  simpa using option_right_coefficient (e.optionElim k) P
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def finitePolynomialCoefficientEquiv (R:Type) [CommSemiring R] (n:ℕ) :
    MvPolynomial (Fin (n+1)) R ≃ₐ[R] MvPolynomial (Fin n) (Polynomial R) :=
  (MvPolynomial.renameEquiv R (_root_.finSuccEquiv n)).trans (MvPolynomial.optionEquivRight R (Fin n))
lemma finite_polynomial_coefficient_equiv_coeff {R:Type} [CommSemiring R] (n:ℕ)
    (P:MvPolynomial (Fin (n+1)) R) (e:Fin n →₀ ℕ) (k:ℕ) :
    ((finitePolynomialCoefficientEquiv R n P).coeff e).coeff k=P.coeff (e.cons k) := by
  change ((optionEquivRight R (Fin n) (rename (_root_.finSuccEquiv n) P)).coeff e).coeff k=_
  rw [option_right_coefficient_aux]
  have hMap:(e.cons k).mapDomain (_root_.finSuccEquiv n)=e.optionElim k := by
    apply Finsupp.ext
    intro i
    cases i <;> simp
  rw [←hMap,MvPolynomial.coeff_rename_mapDomain _ (_root_.finSuccEquiv n).injective]
lemma finite_polynomial_coefficient_degree_lt (n B:ℕ) (hB:0 < B)
    (P:MvPolynomial (Fin (n+1)) ℤ)
    (hSupport:∀m∈P.support,∀i,m i < B) (e:Fin n →₀ ℕ) :
    ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree < B := by
  by_cases hZero:(finitePolynomialCoefficientEquiv ℤ n P).coeff e=0
  · simpa only [hZero,Polynomial.natDegree_zero] using hB
  · have hCoeff:((finitePolynomialCoefficientEquiv ℤ n P).coeff e).coeff
        ((finitePolynomialCoefficientEquiv ℤ n P).coeff e).natDegree≠0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hZero
    rw [finite_polynomial_coefficient_equiv_coeff] at hCoeff
    have hh:=hSupport _ (MvPolynomial.mem_support_iff.mpr hCoeff) 0
    simpa using hh
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def polynomialAtParameter {K : Type} [CommRing K] (n : ℕ) :
    Polynomial K →+* MvPolynomial (Fin (n+1)) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
noncomputable def flattenPolynomialParameter {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) : MvPolynomial (Fin (n+1)) K :=
  MvPolynomial.eval₂Hom (polynomialAtParameter n) (fun j=>MvPolynomial.X j.succ) p

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_monomial {K : Type} [CommRing K] {n : ℕ}
    (u : Fin n →₀ ℕ) (r : ℕ) (a : K) :
    flattenPolynomialParameter (MvPolynomial.monomial u (Polynomial.monomial r a)) =
      MvPolynomial.monomial (u.cons r) a := by
  classical
  rw [flattenPolynomialParameter,MvPolynomial.eval₂Hom_monomial]
  simp only [polynomialAtParameter,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial,
    MvPolynomial.monomial_eq,Finsupp.prod_pow]
  rw [Fin.prod_univ_succ]
  simp only [Finsupp.cons_zero,Finsupp.cons_succ]
  ring
lemma flatten_polynomial_parameter_coeff {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial K)) (u : Fin n →₀ ℕ) (r : ℕ) :
    (flattenPolynomialParameter p).coeff (u.cons r) = (p.coeff u).coeff r := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,Polynomial.coeff_add] at hp hq ⊢
    rw [hp,hq]
  | monomial v a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [flattenPolynomialParameter,map_add,MvPolynomial.coeff_add,
        Polynomial.coeff_add] at ha hb ⊢
      rw [ha,hb]
    | monomial j a =>
      rw [flatten_polynomial_parameter_monomial,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
      by_cases huv : v = u
      · subst v
        by_cases hj : j = r
        · subst j
          simp
        · have hne : u.cons j ≠ u.cons r := by
            intro h
            exact hj (congrArg (fun e : Fin (n+1) →₀ ℕ => e 0) h)
          simp [hne,hj,Ne.symm hj,Polynomial.coeff_monomial]
      · have hne : v.cons j ≠ u.cons r := by
          intro h
          apply huv
          ext i
          exact congrArg (fun e : Fin (n+1) →₀ ℕ => e i.succ) h
        simp [hne,huv,Ne.symm huv]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_polynomial_coefficient_equiv_flatten {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    finitePolynomialCoefficientEquiv R n (flattenPolynomialParameter p) = p := by
  ext u r
  rw [finite_polynomial_coefficient_equiv_coeff,flatten_polynomial_parameter_coeff]
lemma generator_auxiliary_flatten_eq_equiv_symm {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) (Polynomial R)) :
    flattenPolynomialParameter p = (finitePolynomialCoefficientEquiv R n).symm p := by
  apply (finitePolynomialCoefficientEquiv R n).injective
  rw [finite_polynomial_coefficient_equiv_flatten,AlgEquiv.apply_symm_apply]
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma homogenizeAll_coefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map f (homogenizeAll d p)=homogenizeAll d (MvPolynomial.map f p) := by
  classical
  unfold homogenizeAll
  rw [map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.coeff_map]
  apply (Finset.sum_subset (MvPolynomial.support_map_subset f p) ?_).symm
  intro e he hne
  have hz : f (p.coeff e)=0 := by
    by_contra hn
    exact hne (by simpa only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using hn)
  rw [hz]
  exact MvPolynomial.monomial_zero

end APSCounting893.Main
end Component_5

section Component_6
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliaryEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryEquation F c alpha i)=
      auxiliaryEquation (fun j => MvPolynomial.map f (F j)) (fun j => f (c j)) (fun j => f (alpha j)) i := by
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left,map_sub,MvPolynomial.map_X,MvPolynomial.map_rename,MvPolynomial.map_map]
    congr 2
    apply congrArg (fun g => MvPolynomial.map g (F j))
    ext z
    simp
  · intro j
    simp [Fin.addCases_right]


lemma auxiliaryHForm_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (lambda : Fin (n+1) → K) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryHForm lambda)=auxiliaryHForm (fun j => f (lambda j)) := by
  simp [auxiliaryHForm,map_sum]

end APSCounting893.Main
end Component_6

section Component_7
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliaryPerturbedEquation_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (degrees : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    MvPolynomial.map (MvPolynomial.map f) (auxiliaryPerturbedEquation F c alpha degrees i)=
      auxiliaryPerturbedEquation (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) degrees i := by
  simp only [auxiliaryPerturbedEquation,map_add,homogenizeAll_coefficient_map,auxiliaryEquation_map,
    map_mul,map_pow,MvPolynomial.map_C,MvPolynomial.map_X]

lemma homogeneousResultant_coefficient_map {K L : Type} [CommRing K] [CommRing L]
    (f : K →+* L) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) K) :
    f (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map f (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : f.comp (Int.castRingHom K)=Int.castRingHom L := by ext z;simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl

lemma auxiliaryResultant_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lambda : Fin (n+1) → K) (degrees : Fin (n+(n+1)) → ℕ) :
    MvPolynomial.map f (auxiliaryResultant F c alpha lambda degrees)=
      auxiliaryResultant (fun j => MvPolynomial.map f (F j))
        (fun j => f (c j)) (fun j => f (alpha j)) (fun j => f (lambda j)) degrees := by
  unfold auxiliaryResultant
  rw [homogeneousResultant_coefficient_map]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,auxiliaryHForm_map]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation_map]

end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Classical in
noncomputable def sampleBasisPolynomial (K : Type) [CommRing K]
    (xs : List ℤ) (b j : ℕ) : Polynomial K :=
  Polynomial.ofFn b (fun r => (((xs[j*b+r.val]?).getD 0) : K))
lemma sample_basis_polynomial_coeff (K : Type) [CommRing K]
    (xs : List ℤ) (b j r : ℕ) :
    (sampleBasisPolynomial K xs b j).coeff r =
      if r < b then (((xs[j*b+r]?).getD 0) : K) else 0 := by
  classical
  unfold sampleBasisPolynomial
  by_cases hr : r < b
  · rw [if_pos hr,Polynomial.ofFn_coeff_eq_val_of_lt (n:=b) (i:=r) _ hr]
  · rw [if_neg hr,Polynomial.ofFn_coeff_eq_zero_of_ge (n:=b) (i:=r) _ (by omega)]
lemma sample_basis_polynomial_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) (xs : List ℤ) (b j : ℕ) :
    Polynomial.map phi (sampleBasisPolynomial R xs b j) = sampleBasisPolynomial S xs b j := by
  ext r
  rw [Polynomial.coeff_map,sample_basis_polynomial_coeff,sample_basis_polynomial_coeff]
  split_ifs <;> simp

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma flatten_polynomial_parameter_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) {n : ℕ} (p : MvPolynomial (Fin n) (Polynomial R)) :
    MvPolynomial.map phi (flattenPolynomialParameter p) =
      flattenPolynomialParameter (MvPolynomial.map (Polynomial.mapRingHom phi) p) := by
  classical
  ext e
  obtain ⟨u,r,he⟩ : ∃ (u : Fin n →₀ ℕ) (r : ℕ),e=u.cons r :=
    ⟨e.tail,e 0,(Finsupp.cons_tail e).symm⟩
  subst e
  rw [MvPolynomial.coeff_map,flatten_polynomial_parameter_coeff,
    flatten_polynomial_parameter_coeff,MvPolynomial.coeff_map,Polynomial.coe_mapRingHom,Polynomial.coeff_map]
lemma generator_basis_auxiliary_form_map {R S : Type} [CommRing R] [CommRing S]
    (phi : R →+* S) {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (xs : List ℤ) (b : ℕ) (d : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1)+1)) :
    let paramsR := sampleBasisPolynomial R xs b
    let paramsS := sampleBasisPolynomial S xs b
    let formsR : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R)) :=
      Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => paramsR (n+n+j.val)))
        (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j))
          (fun j => paramsR j.val) (fun j => paramsR (n+j.val)) d)
    let formsS : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial S)) :=
      Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => paramsS (n+n+j.val)))
        (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (MvPolynomial.map phi (F j)))
          (fun j => paramsS j.val) (fun j => paramsS (n+j.val)) d)
    MvPolynomial.map (MvPolynomial.map (Polynomial.mapRingHom phi)) (formsR i) = formsS i := by
  classical
  dsimp only
  have hComp : (Polynomial.mapRingHom phi).comp (Polynomial.C : R →+* Polynomial R) =
      (Polynomial.C : S →+* Polynomial S).comp phi := by
    ext a
    simp
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last,auxiliaryHForm_map,Polynomial.coe_mapRingHom,sample_basis_polynomial_map]
  · simp only [Fin.lastCases_castSucc,auxiliaryPerturbedEquation_map,
      Polynomial.coe_mapRingHom,sample_basis_polynomial_map,MvPolynomial.map_map,hComp]
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma field_auxiliary_homogenize_homogeneous {R : Type} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (d : ℕ) (hd : p.totalDegree ≤ d) :
    (homogenizeAll d p).IsHomogeneous d := by
  classical
  apply MvPolynomial.IsHomogeneous.sum
  intro e he
  apply MvPolynomial.isHomogeneous_monomial
  rw [map_add,Finsupp.degree_single,Finsupp.degree_mapDomain,Finsupp.degree_eq_sum]
  have hsum : (∑ i : Fin n,e i)=e.sum (fun _ k=>k):=
    (e.sum_fintype (fun _ k=>k) (fun _=>rfl)).symm
  rw [hsum]
  exact Nat.sub_add_cancel ((MvPolynomial.le_totalDegree he).trans hd)

lemma field_auxiliary_separating_homogeneous {K : Type} [CommRing K] {n : ℕ}
    (lambda : Fin (n+1) → K) : (auxiliaryHForm lambda).IsHomogeneous 2 := by
  classical
  unfold auxiliaryHForm
  apply MvPolynomial.IsHomogeneous.add
  · apply MvPolynomial.IsHomogeneous.sub
    · simpa only [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1)) (MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) K)).mul
          (MvPolynomial.isHomogeneous_X_pow (0 : Fin (n+(n+1)+1)) 2)
    · have hlin : (∑ j : Fin (n+1),MvPolynomial.C (MvPolynomial.C (lambda j) : MvPolynomial (Fin 4) K)*
          MvPolynomial.X (j.natAdd n).succ).IsHomogeneous 1 := by
        apply MvPolynomial.IsHomogeneous.sum
        intro j hj
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1)) (MvPolynomial.C (lambda j) : MvPolynomial (Fin 4) K)).mul
            (MvPolynomial.isHomogeneous_X (MvPolynomial (Fin 4) K) (j.natAdd n).succ)
      exact (MvPolynomial.isHomogeneous_X (MvPolynomial (Fin 4) K) (0 : Fin (n+(n+1)+1))).mul hlin
  · apply MvPolynomial.IsHomogeneous.sum
    intro j hj
    simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1)) (MvPolynomial.X (1 : Fin 4)^(j.val+1) : MvPolynomial (Fin 4) K)).mul
        (MvPolynomial.isHomogeneous_X_pow j.succ 2)

end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.FieldGeometry
open MvPolynomial
lemma coefficient_map_totalDegree_le {R S sigma : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial sigma R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset f p he)

lemma affineLineEquations_degree_bound
    {K : Type} [Field K] (F : ReducedMap K) (c alpha : Affine K F.n)
    (i : Fin ((F.n+1)+F.n)) :
    (affineLineEquations F.toRawMap c alpha i).totalDegree ≤ F.d := by
  classical
  have hd : 1 ≤ F.d := by have := F.degree_ge_two; omega
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [affineLineEquations, Fin.addCases_left]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · simpa only [totalDegree_X] using hd
    · apply (totalDegree_rename_le _ _).trans
      apply (coefficient_map_totalDegree_le
        (Polynomial.C : K →+* Polynomial K) (F.F j)).trans
      exact F.degree_bound j
  · simp only [affineLineEquations, Fin.addCases_right]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · simpa only [totalDegree_X] using hd
      · apply (totalDegree_mul _ _).trans
        simpa only [totalDegree_C, totalDegree_X, zero_add] using hd
    · simpa only [totalDegree_C] using Nat.zero_le F.d
end APSCounting893.Main.FieldGeometry
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
lemma generator_auxiliary_affine_degree
    {K : Type} [CommRing K] [Nontrivial K] {n : ℕ} (F : Fin (n+1) → MvPolynomial (Fin n) K)
    (c alpha : Fin n → K) (D : ℕ) (hD : 1 ≤ D)
    (hF : ∀ j,(F j).totalDegree ≤ D) (i : Fin (n+(n+1))) :
    (auxiliaryEquation F c alpha i).totalDegree ≤ D := by
  classical
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i = j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · simpa only [totalDegree_X] using hD
    · exact (totalDegree_rename_le _ _).trans
        ((FieldGeometry.coefficient_map_totalDegree_le _ _).trans (hF j))
  · simp only [Fin.addCases_right]
    apply (totalDegree_sub _ _).trans
    apply max_le
    · apply (totalDegree_sub _ _).trans
      apply max_le
      · simpa only [totalDegree_X] using hD
      · apply (totalDegree_mul _ _).trans
        simpa only [totalDegree_C,totalDegree_X,zero_add] using hD
    · simpa only [totalDegree_C] using Nat.zero_le D
lemma generator_auxiliary_perturbed_homogeneous
    {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (D : ℕ) (hD : 1 ≤ D) (hF : ∀ j,(F j).totalDegree ≤ D)
    (i : Fin (n+(n+1))) :
    (auxiliaryPerturbedEquation F c alpha (fun _ => D) i).IsHomogeneous D := by
  unfold auxiliaryPerturbedEquation
  apply MvPolynomial.IsHomogeneous.add
  · exact field_auxiliary_homogenize_homogeneous _ D
      (generator_auxiliary_affine_degree F c alpha D hD hF i)
  · simpa only [zero_add] using
      (MvPolynomial.isHomogeneous_C (Fin (n+(n+1)+1))
        (MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) K)).mul
        (MvPolynomial.isHomogeneous_X_pow i.succ D)
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma resultant_map_any_ring {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) R) :
    φ (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map φ (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : φ.comp (Int.castRingHom R)=Int.castRingHom S := by ext z; simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl

end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma generator_auxiliary_resultant_reduction
    {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) R)
    (c alpha : Fin n → Polynomial R) (lam : Fin (n+1) → Polynomial R)
    (d : Fin (n+(n+1)) → ℕ) (rho : Polynomial R →+* S) :
    let forms : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R)) :=
      Fin.lastCases (auxiliaryHForm lam)
        (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j)) c alpha d)
    let U := fun i => MvPolynomial.map
      (finitePolynomialCoefficientEquiv R 4).symm.toRingEquiv.toRingHom (forms i)
    MvPolynomial.map rho
      (finitePolynomialCoefficientEquiv R 4 (homogeneousResultant (Fin.lastCases 2 d) U)) =
      auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
        (fun j => rho (c j)) (fun j => rho (alpha j)) (fun j => rho (lam j)) d := by
  classical
  dsimp only
  let E := finitePolynomialCoefficientEquiv R 4
  let forms : Fin (n+(n+1)+1) →
      MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R)) :=
    Fin.lastCases (auxiliaryHForm lam)
      (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j)) c alpha d)
  let U := fun i => MvPolynomial.map E.symm.toRingEquiv.toRingHom (forms i)
  have hBack (q : MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial R))) :
      MvPolynomial.map E.toRingEquiv.toRingHom (MvPolynomial.map E.symm.toRingEquiv.toRingHom q) = q := by
    rw [MvPolynomial.map_map]
    have hId : E.toRingEquiv.toRingHom.comp E.symm.toRingEquiv.toRingHom = RingHom.id _ := by
      apply RingHom.ext
      intro p
      exact E.apply_symm_apply p
    rw [hId,MvPolynomial.map_id]
  have hResult : E (homogeneousResultant (Fin.lastCases 2 d) U) =
      auxiliaryResultant (fun j => MvPolynomial.map Polynomial.C (F j)) c alpha lam d := by
    rw [show E (homogeneousResultant (Fin.lastCases 2 d) U) =
      E.toRingEquiv.toRingHom (homogeneousResultant (Fin.lastCases 2 d) U) from rfl]
    rw [resultant_map_any_ring]
    change homogeneousResultant (Fin.lastCases 2 d)
      (fun i => MvPolynomial.map E.toRingEquiv.toRingHom
        (MvPolynomial.map E.symm.toRingEquiv.toRingHom (forms i))) = _
    simp only [hBack]
    rfl
  change MvPolynomial.map rho (E (homogeneousResultant (Fin.lastCases 2 d) U)) = _
  rw [hResult,auxiliaryResultant_map]
  simp only [MvPolynomial.map_map]
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Turing.MultiTapeTM
lemma generator_sampled_resultant_coefficient_language_proof
    (N D B : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hD : ComputableTidilyInPolyTime D encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        let x := frame (C.encode++encodeList encodeInt xs)++b.bits
        let delta := 2^(C.gates.length+1)
        N x=n+(n+1) → D x=delta →
        (∀ i,i<n+(n+1) → degree (x,i)=delta) → degree (x,n+(n+1))=2 →
        N x+1≤x.length → 5≤x.length →
        (b+(n+(n+1))+1)*(∑ i : Fin (n+(n+1)+1),
          ∏ q∈Finset.univ.erase i,Fin.lastCases 2 (fun _ : Fin (n+(n+1)) => delta) q)<B x →
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          (∀ j,(F j).totalDegree≤delta) →
          ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
            f.Monic → 0<f.natDegree →
            let rho : Polynomial ℤ →+* AdjoinRoot f :=
              (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
            let params := fun j => rho (sampleBasisPolynomial ℤ xs b j)
            let R := auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
              (fun j : Fin n => params j.val) (fun j : Fin n => params (n+j.val))
              (fun j : Fin (n+1) => params (n+n+j.val)) (fun _ => delta)
            ∀ t : ℕ,
              L (pairWord (frame x++t.bits) (encodeNat p++encodeList encodeNat
                ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
                R.coeff (Finsupp.equivFunOnFinite.symm
                  (fun i : Fin 4 => t/(B x)^i.val%B x))=0 := by
  classical
  obtain ⟨G,c,h,source,hBits,hHeight,hPositive,hSource,hGrid⟩ :=
    generator_sampled_input_grid_values B hB
  obtain ⟨L,hL,hCore⟩ := finite_extension_resultant_coefficient_zero_in_ch
    4 G N D B degree source 63169 c h hBits hHeight hPositive hN hD hB hDegree hSource
  refine ⟨L,hL,?_⟩
  intro n C xs b hOutput hValid hNoDiv
  try dsimp only
  let x := frame (C.encode++encodeList encodeInt xs)++b.bits
  let delta := 2^(C.gates.length+1)
  intro hNv hDv hDeg hDegLast hLen hFive hBound F hFQ hFD p hp f hf hfDeg
  try dsimp only
  let params := sampleBasisPolynomial ℤ xs b
  let forms : Fin (n+(n+1)+1) →
      MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℤ)) :=
    Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => params (n+n+j.val)))
      (auxiliaryPerturbedEquation (fun j => MvPolynomial.map Polynomial.C (F j))
        (fun j => params j.val) (fun j => params (n+j.val)) (fun _ => delta))
  let U := fun i => MvPolynomial.map
    (finitePolynomialCoefficientEquiv ℤ 4).symm.toRingEquiv.toRingHom (forms i)
  let deg : Fin (n+(n+1)+1) → ℕ := Fin.lastCases 2 (fun _ => delta)
  have hDelta : 2≤delta := by
    dsimp [delta]
    exact Nat.le_self_pow (by omega) 2
  have hDegEq (i : Fin (n+(n+1)+1)) : degree (x,i.val)=deg i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.val_last,deg,Fin.lastCases_last] using hDegLast
    · simpa only [Fin.coe_castSucc,deg,Fin.lastCases_castSucc] using hDeg j.val j.isLt
  have hDegPos (i : Fin (n+(n+1)+1)) : 0<deg i := by
    refine Fin.lastCases (by simp [deg]) (fun j => ?_) i
    simpa only [deg,Fin.lastCases_castSucc] using (by omega : 0<delta)
  have hSumPos : 0<∑ i : Fin (n+(n+1)+1),∏ q∈Finset.univ.erase i,deg q := by
    apply Finset.sum_pos'
    · intro i hi
      exact Nat.zero_le _
    · refine ⟨0,Finset.mem_univ _,?_⟩
      exact Finset.prod_pos (fun q hq => hDegPos q)
  have hHB : b+(n+(n+1))+1<B x :=
    (Nat.le_mul_of_pos_right _ hSumPos).trans_lt hBound
  have hBpos : 0<B x := (Nat.zero_le _).trans_lt hHB
  have hFormDegree (i : Fin (n+(n+1)+1)) (e) : ((U i).coeff e).totalDegree≤b+(n+(n+1))+1 := by
    dsimp only [U]
    rw [MvPolynomial.coeff_map]
    change ((finitePolynomialCoefficientEquiv ℤ 4).symm ((forms i).coeff e)).totalDegree≤_
    rw [←generator_auxiliary_flatten_eq_equiv_symm]
    exact generator_basis_auxiliary_form_degree ℤ F xs b (fun _ => delta) i e
  have hHom (i : Fin (n+(n+1)+1)) : (U i).IsHomogeneous (degree (x,i.val)) := by
    rw [hDegEq]
    apply MvPolynomial.IsHomogeneous.map
    change (forms i).IsHomogeneous (deg i)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [forms,deg,Fin.lastCases_last] using field_auxiliary_separating_homogeneous
        (fun j : Fin (n+1) => params (n+n+j.val))
    · simpa only [forms,deg,Fin.lastCases_castSucc] using
        generator_auxiliary_perturbed_homogeneous
          (fun j => MvPolynomial.map Polynomial.C (F j))
          (fun j => params j.val) (fun j => params (n+j.val)) delta (by omega)
          (fun j => (FieldGeometry.coefficient_map_totalDegree_le Polynomial.C (F j)).trans (hFD j)) j
  have hCoreX := hCore x p hp f hf hfDeg
  rw [hNv] at hCoreX
  have hPos (i : ℕ) (hi : i≤n+(n+1)) : 0<degree (x,i) := by
    exact (hDegEq ⟨i,by omega⟩).symm ▸ hDegPos ⟨i,by omega⟩
  have hUpper (i : ℕ) (hi : i≤n+(n+1)) : degree (x,i)≤D x := by
    rw [hDv,hDegEq ⟨i,by omega⟩]
    refine Fin.lastCases (by simpa only [deg,Fin.lastCases_last] using hDelta)
      (fun j => by simp only [deg,Fin.lastCases_castSucc];rfl) (⟨i,by omega⟩ : Fin (n+(n+1)+1))
  have hInputGrid (a : Fin ((B x)^5+1)) (i : Fin (n+(n+1)+1))
      (t : Fin ((D x+2)^(n+(n+1)+1))) :
      rationalNodeValue G (source (frame x++a.val.bits,(i.val,t.val))) =
        MvPolynomial.eval (fun v : Fin 5 => ((a.val : ℚ)+1)^((B x)^v.val))
          (MvPolynomial.map (Int.castRingHom ℚ)
            ((U i).coeff (Finsupp.equivFunOnFinite.symm
              (fun v : Fin (n+(n+1)+1) => t.val/(D x+2)^v.val%(D x+2))))) := by
    let e : Fin (n+(n+1)+1) →₀ ℕ := Finsupp.equivFunOnFinite.symm
      (fun v : Fin (n+(n+1)+1) => t.val/(delta+2)^v.val%(delta+2))
    let formsQ : Fin (n+(n+1)+1) →
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) (Polynomial ℚ)) :=
      Fin.lastCases (auxiliaryHForm (fun j : Fin (n+1) => sampleBasisPolynomial ℚ xs b (n+n+j.val)))
        (auxiliaryPerturbedEquation
          (fun j => MvPolynomial.map Polynomial.C
            (circuitPolynomials .rational C (Fin.cast hOutput.symm j)))
          (fun j => sampleBasisPolynomial ℚ xs b j.val)
          (fun j => sampleBasisPolynomial ℚ xs b (n+j.val)) (fun _ => delta))
    have hMap : MvPolynomial.map (Int.castRingHom ℚ) ((U i).coeff e) =
        flattenPolynomialParameter ((formsQ i).coeff e) := by
      dsimp only [U]
      rw [MvPolynomial.coeff_map]
      change MvPolynomial.map (Int.castRingHom ℚ)
        ((finitePolynomialCoefficientEquiv ℤ 4).symm ((forms i).coeff e)) = _
      rw [←generator_auxiliary_flatten_eq_equiv_symm,
        flatten_polynomial_parameter_map,←MvPolynomial.coeff_map]
      have hm := generator_basis_auxiliary_form_map (Int.castRingHom ℚ) F xs b (fun _ => delta) i
      simp only [hFQ] at hm
      change MvPolynomial.map (MvPolynomial.map (Polynomial.mapRingHom (Int.castRingHom ℚ)))
        (forms i)=formsQ i at hm
      exact congrArg (fun q : MvPolynomial (Fin (n+(n+1)+1))
        (MvPolynomial (Fin 4) (Polynomial ℚ)) => flattenPolynomialParameter (q.coeff e)) hm
    have hSupport : ∀ e'∈(MvPolynomial.map (Int.castRingHom ℚ) ((U i).coeff e)).support,
        ∀ v,e' v<B x := by
      intro e' he v
      exact ((MvPolynomial.le_degreeOf_of_mem_support v he).trans
        ((MvPolynomial.degreeOf_le_totalDegree _ v).trans
          ((FieldGeometry.coefficient_map_totalDegree_le _ _).trans (hFormDegree i e)))).trans_lt hHB
    have hg := hGrid n C xs b hOutput hValid hNoDiv i t.val
    change (∀ e'∈(flattenPolynomialParameter ((formsQ i).coeff e)).support,∀v,e' v<B x) →
      ∀ a : ℕ,rationalNodeValue G (source (frame x++a.bits,(i.val,t.val))) =
        MvPolynomial.eval (fun v : Fin 5 => ((a+1 : ℕ) : ℚ)^((B x)^v.val))
          (flattenPolynomialParameter ((formsQ i).coeff e)) at hg
    rw [←hMap] at hg
    have hh := hg hSupport a.val
    simpa only [hDv,x,e,delta,Nat.cast_add,Nat.cast_one] using hh
  have hBound' : ∃ H : ℕ,(∀ i e,((U i).coeff e).totalDegree≤H) ∧
      H*(∑ i : Fin (n+(n+1)+1),∏ q∈Finset.univ.erase i,degree (x,q.val))<B x := by
    refine ⟨b+(n+(n+1))+1,hFormDegree,?_⟩
    simpa only [hDegEq] using hBound
  have hLength : n+(n+1)+1≤x.length := by simpa only [hNv] using hLen
  have hFinal := hCoreX U hLength hFive hBpos hPos hUpper hHom hBound' hInputGrid
  have hDegFun : (fun i : Fin (n+(n+1)+1) => degree (x,i.val))=deg := funext hDegEq
  rw [hDegFun] at hFinal
  intro t
  rw [hFinal t]
  have hR := generator_auxiliary_resultant_reduction F (fun j => params j.val)
    (fun j => params (n+j.val)) (fun j => params (n+n+j.val)) (fun _ => delta)
    ((AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p))))
  exact Iff.of_eq (congrArg (fun q : MvPolynomial (Fin 4) (AdjoinRoot f) => q.coeff
    (Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => t/(B x)^i.val%B x))=0) hR)
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma encodeNat_length_pos (n : ℕ) : 0<(encodeNat n).length := by
  simp [encodeNat]

lemma arithmeticGate_encode_length_pos {n : ℕ} (g : ArithmeticGate n) : 0<g.encode.length := by
  cases g <;> simp [ArithmeticGate.encode,encodeNat]

lemma gates_length_le_flatMap_encode {n : ℕ} (gs : List (ArithmeticGate n)) :
    gs.length≤(gs.flatMap ArithmeticGate.encode).length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg:=arithmeticGate_encode_length_pos g
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

lemma circuit_gates_length_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.gates.length≤C.encode.length := by
  have hh:=gates_length_le_flatMap_encode C.gates
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma output_count_le_encode {n : ℕ} (C : ArithmeticCircuit n) : C.outputs.length≤C.encode.length := by
  have hh : C.outputs.length≤(C.outputs.flatMap encodeNat).length := by
    induction C.outputs with
    | nil => rfl
    | cons o os ih =>
      have ho:=encodeNat_length_pos o
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  simp only [ArithmeticCircuit.encode,encodeList,List.length_append]
  omega

lemma ReducedCircuit.dimension_le_encode (I : ReducedCircuit) : I.n+1≤I.C.encode.length := by
  rw [←I.outputCount]
  exact output_count_le_encode I.C

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_common_degree_sample_metadata_proof :
    ∃ (n bound : Word → ℕ) (degree : Word × ℕ → ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit r) (xs : List ℤ),
        ValidCircuit .rational C →
        let x := C.encode++encodeList encodeInt xs
        n x = r ∧ bound x = 2^(C.gates.length+1) ∧
        (∀ i, i < r+(r+1) → degree (x,i) = 2^(C.gates.length+1)) ∧
        degree (x,r+(r+1)) = 2 := by
  obtain ⟨data,hData,hDataValue⟩ := native_sampled_circuit_input_data
  obtain ⟨D,O,B,hD,hO,hB,hBValue,hDegrees⟩ := circuit_formal_degree_metadata
  let raw : Word → RawCircuit := fun w => (data w).1.1
  have hRaw : ComputableTidilyInPolyTime raw encBits encRawCircuit := hData.fst'.fst'
  let n : Word → ℕ := fun w => (raw w).1
  let bound : Word → ℕ := fun w => B (raw w)
  let degree : Word × ℕ → ℕ := fun q =>
    if q.2 < n q.1+(n q.1+1) then bound q.1 else 2
  have hn : ComputableTidilyInPolyTime n encBits encNat := hRaw.fst'
  have hBound : ComputableTidilyInPolyTime bound encBits encNat := hB.comp hRaw
  have hx := fst encBits encNat
  have hi := snd encBits encNat
  have hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat :=
    ite_decide (binary_lt' hi (binary_add' (hn.comp hx) (binary_add' (hn.comp hx) (const 1))))
      (hBound.comp hx) (const 2)
  refine ⟨n,bound,degree,hn,hBound,hDegree,?_⟩
  intro r C xs hValid
  dsimp only
  let x := C.encode++encodeList encodeInt xs
  have hRawValue : raw x = C.raw :=
    congrArg (fun z : (RawCircuit × Word) × List (Bool × ℕ) => z.1.1)
      (hDataValue r C xs hValid)
  have hnValue : n x = r := by
    change (raw x).1 = r
    rw [hRawValue]
    rfl
  have hBoundValue : bound x = 2^(C.gates.length+1) := by
    change B (raw x) = _
    rw [hRawValue,hBValue]
    simp only [ArithmeticCircuit.raw,List.length_map]
  refine ⟨hnValue,hBoundValue,?_,?_⟩
  · intro i hi
    change (if i < n x+(n x+1) then bound x else 2) = _
    rw [hnValue,hBoundValue,if_pos hi]
  · change (if r+(r+1) < n x+(n x+1) then bound x else 2) = 2
    rw [hnValue,if_neg (lt_irrefl _)]
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_general_sampled_scalar_data :
    ∃ scalar : Word × ℕ → Bool × ℕ,
      ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (j : ℕ),
        ValidCircuit .rational C →
        scalar (C.encode++encodeList encodeInt xs,j) =
          (decide (((xs[j]?).getD 0)<0),((xs[j]?).getD 0).natAbs) := by
  obtain ⟨data,hData,hValue⟩ := native_sampled_circuit_input_data
  let scalar : Word × ℕ → Bool × ℕ := fun q => ((data q.1).2[q.2]?).getD (false,0)
  have hScalar : ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) :=
    listGetD_binary (encA:=encPair encBool encNat) (false,0)
      (hData.comp (fst encBits encNat)).snd' (snd encBits encNat)
  refine ⟨scalar,hScalar,?_⟩
  intro n C xs j hValid
  dsimp only [scalar]
  rw [hValue n C xs hValid]
  simp only [List.getElem?_map]
  cases h : xs[j]? <;> simp [h]
end APSCounting893.Main
end Component_18

section Component_19

set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def generatorSampleWord {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ) : Word :=
  frame (C.encode++encodeList encodeInt xs)++b.bits
def generatorSampleBlock (x : Word) : ℕ := ofBits (dropFrame x)
lemma native_generator_sample_block : ComputableTidilyInPolyTime generatorSampleBlock encBits encNat :=
  bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
lemma generator_sample_word_block {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ) :
    generatorSampleBlock (generatorSampleWord C xs b) = b := by
  simp only [generatorSampleBlock,generatorSampleWord,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
lemma native_generator_sample_input_data :
    ∃ (n bound : Word → ℕ) (scalar : Word × ℕ → Bool × ℕ),
      ComputableTidilyInPolyTime n encBits encNat ∧
      ComputableTidilyInPolyTime bound encBits encNat ∧
      ComputableTidilyInPolyTime scalar (encPair encBits encNat) (encPair encBool encNat) ∧
      ∀ (r : ℕ) (C : ArithmeticCircuit r) (xs : List ℤ) (b : ℕ),
        ValidCircuit .rational C →
        n (generatorSampleWord C xs b) = r ∧
        bound (generatorSampleWord C xs b) = 2^(C.gates.length+1) ∧
        ∀ j : ℕ,scalar (generatorSampleWord C xs b,j) =
          (decide (((xs[j]?).getD 0)<0),((xs[j]?).getD 0).natAbs) := by
  obtain ⟨n,bound,degree,hn,hBound,hDegree,hValue⟩ := native_common_degree_sample_metadata_proof
  obtain ⟨scalar,hScalar,hScalarValue⟩ := native_general_sampled_scalar_data
  refine ⟨n ∘ unframe,bound ∘ unframe,(fun q => scalar (unframe q.1,q.2)),
    hn.comp ComputableTidilyInPolyTime.unframe,hBound.comp ComputableTidilyInPolyTime.unframe,
    hScalar.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod (snd encBits encNat)),?_⟩
  intro r C xs b hValid
  simp only [Function.comp_apply,generatorSampleWord,unframe_frame_append]
  obtain ⟨hN,hD,hRest⟩ := hValue r C xs hValid
  exact ⟨hN,hD,fun j => hScalarValue r C xs j hValid⟩
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_binaryListProduct :
    ComputableTidilyInPolyTime (List.prod : List ℕ → ℕ) (encList encNat) encNat := by
  have hq:=fst (encPair (encList encNat) encNat) encNat
  have h:=foldlWith_of_bounded_growth (encA:=encNat) (encL:=encList encNat)
    (encB:=encNat) (par:=fun l : List ℕ=>l) (list:=fun l=>l)
    (step:=fun _ s a=>s*a) id' id' (const 1)
    (binary_mul.comp (hq.snd'.prod (snd _ _)))
    (growth:=fun l=>(encList encNat l).length+1) (.add .self (.const 1))
    (fun l s a ha=>by
      have hh:=length_le_encList_of_mem encNat ha
      simp only [encNat_apply,Nat.size_eq_bits_len] at hh ⊢
      have hm:=Nat.size_mul_le s a
      omega)
  simpa only [←List.prod_eq_foldl] using h
end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).sum
lemma native_bounded_sum_range :
    ComputableTidilyInPolyTime List.range encUnary (encList encNat) := by
  have h:=(map unary_to_binary).comp range
  apply h.of_enc_eq
  intro n
  congr 1
  exact (List.map_id (List.range n)).symm
lemma native_boundedBinarySum (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinarySum n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact binary_sum.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma boundedBinarySum_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinarySum n term x=∑ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinarySum
  rw [min_eq_left hn]
  have h (m : ℕ) : ((List.range m).map (fun i=>term (x,i))).sum=
      ∑ i∈Finset.range m,term (x,i) := by
    induction m with
    | zero=>simp
    | succ m hm=>
      simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
        List.sum_nil,add_zero,Finset.sum_range_succ,hm]
  rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun i=>term (x,i)) (n x)).symm
end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boundedBinaryProduct (n : Word → ℕ) (term : Word × ℕ → ℕ) (x : Word) : ℕ :=
  ((List.range (min (n x) x.length)).map (fun i=>term (x,i))).prod
lemma native_boundedBinaryProduct (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (ht : ComputableTidilyInPolyTime term (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (boundedBinaryProduct n term) encBits encNat := by
  have hLength:=unary_to_binary.comp length_bits
  have hClamp : ComputableTidilyInPolyTime (fun x=>min (n x) x.length) encBits encNat := by
    apply (ite_decide (binary_le' hn hLength) hn hLength).of_enc_eq
    intro x
    by_cases hx : n x ≤ x.length
    · simp only [Function.comp_apply,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,hx,ite_false,min_eq_right (by omega : x.length ≤ n x)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun x=>Nat.min_le_right _ _)
  exact native_binaryListProduct.comp (mapWithInput (native_bounded_sum_range.comp hUnary) ht)
lemma list_range_map_prod_fin (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).prod=∏ i : Fin n,f i.val := by
  rw [Fin.prod_univ_eq_prod_range]
  induction n with
  | zero=>simp
  | succ n hn=>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.prod_append,List.prod_cons,
      List.prod_nil,mul_one,Finset.prod_range_succ,hn]
lemma boundedBinaryProduct_of_le (n : Word → ℕ) (term : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    boundedBinaryProduct n term x=∏ i : Fin (n x),term (x,i.val) := by
  unfold boundedBinaryProduct
  rw [min_eq_left hn,list_range_map_prod_fin]
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def degreeMetadataIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_degreeMetadataIndexWord :
    ComputableTidilyInPolyTime degreeMetadataIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
def degreePrefixProduct (degree : Word × ℕ → ℕ) (q : Word × ℕ) : ℕ :=
  boundedBinaryProduct (fun w=>ofBits (dropFrame w))
    (fun p=>degree (unframe p.1,p.2)) (degreeMetadataIndexWord q)
def degreePrefixSum (degree : Word × ℕ → ℕ) (q : Word × ℕ) : ℕ :=
  boundedBinarySum (fun w=>ofBits (dropFrame w))
    (fun p=>degree (unframe p.1,p.2)) (degreeMetadataIndexWord q)
lemma native_degreePrefixProduct (degree : Word × ℕ → ℕ)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (degreePrefixProduct degree) (encPair encBits encNat) encNat :=
  (native_boundedBinaryProduct _ _ (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
    (hd.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod
      (snd encBits encNat)))).comp native_degreeMetadataIndexWord
lemma native_degreePrefixSum (degree : Word × ℕ → ℕ)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (degreePrefixSum degree) (encPair encBits encNat) encNat :=
  (native_boundedBinarySum _ _ (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
    (hd.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod
      (snd encBits encNat)))).comp native_degreeMetadataIndexWord
def omittedDegreeProduct (n : Word → ℕ) (degree : Word × ℕ → ℕ) (w : Word) : ℕ :=
  boundedBinaryProduct (fun u=>n (unframe u))
    (fun q=>if q.2=ofBits (dropFrame q.1) then 1 else degree (unframe q.1,q.2)) w
lemma native_omittedDegreeProduct (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (omittedDegreeProduct n degree) encBits encNat := by
  have hx:=fst encBits encNat
  have hi:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hx)
  have hValue:=hd.comp ((ComputableTidilyInPolyTime.unframe.comp hx).prod (snd encBits encNat))
  exact native_boundedBinaryProduct _ _ (hn.comp ComputableTidilyInPolyTime.unframe)
    (ite_decide (decide_eq' (snd encBits encNat) hi) (const 1) hValue)
def resultantDegreeMetadata (n : Word → ℕ) (degree : Word × ℕ → ℕ) (x : Word) : ℕ :=
  boundedBinarySum n (fun q=>omittedDegreeProduct n degree (degreeMetadataIndexWord q)) x
lemma native_resultantDegreeMetadata (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (resultantDegreeMetadata n degree) encBits encNat :=
  native_boundedBinarySum _ _ hn ((native_omittedDegreeProduct n degree hn hd).comp native_degreeMetadataIndexWord)
lemma degreePrefixProduct_correct (degree : Word × ℕ → ℕ) (x : Word) (k : ℕ)
    (hk : k ≤ x.length) :
    degreePrefixProduct degree (x,k)=∏ i : Fin k,degree (x,i.val) := by
  have hLen : k ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [degreePrefixProduct,boundedBinaryProduct,degreeMetadataIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,list_range_map_prod_fin]
lemma degree_sum_range_fin (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum=∑ i : Fin n,f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero=>simp
  | succ n hn=>
    simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,List.sum_cons,
      List.sum_nil,add_zero,Finset.sum_range_succ,hn]
lemma degreePrefixSum_correct (degree : Word × ℕ → ℕ) (x : Word) (k : ℕ)
    (hk : k ≤ x.length) :
    degreePrefixSum degree (x,k)=∑ i : Fin k,degree (x,i.val) := by
  have hLen : k ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [degreePrefixSum,boundedBinarySum,degreeMetadataIndexWord,
    unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,degree_sum_range_fin]
lemma omittedDegreeProduct_frame (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (x : Word) (k : ℕ) (hn : n x ≤ x.length) :
    omittedDegreeProduct n degree (frame x++k.bits)=
      ∏ i : Fin (n x),if i.val=k then 1 else degree (x,i.val) := by
  have hLen : n x ≤ (frame x++k.bits).length := by
    simp only [List.length_append,length_frame]
    omega
  simp only [omittedDegreeProduct,boundedBinaryProduct,unframe_frame_append,
    dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  rw [min_eq_left hLen,list_range_map_prod_fin]
lemma resultantDegreeMetadata_correct (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (x : Word) (hn : n x ≤ x.length) :
    resultantDegreeMetadata n degree x=
      ∑ i : Fin (n x),∏ k∈Finset.univ.erase i,degree (x,k.val) := by
  classical
  rw [resultantDegreeMetadata,boundedBinarySum_of_le _ _ x hn]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show degreeMetadataIndexWord (x,i.val)=frame x++i.val.bits from rfl,
    omittedDegreeProduct_frame n degree x i.val hn]
  rw [←Finset.prod_erase_mul Finset.univ (fun k : Fin (n x)=>if k.val=i.val then 1 else degree (x,k.val))
    (Finset.mem_univ i)]
  simp only [ite_true,mul_one]
  apply Finset.prod_congr rfl
  intro k hk
  have hNe : k.val≠i.val := fun he=>(Finset.mem_erase.mp hk).1 (Fin.ext he)
  rw [if_neg hNe]
lemma uniform_resultant_degree_metadata_proof
    (n : Word → ℕ) (degree : Word × ℕ → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hd : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat) :
    ∃ (P S : Word × ℕ → ℕ) (M : Word → ℕ),
      ComputableTidilyInPolyTime P (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime S (encPair encBits encNat) encNat ∧
      ComputableTidilyInPolyTime M encBits encNat ∧
      (∀ (x : Word) (k : ℕ),k ≤ x.length →
        P (x,k)=(∏ i : Fin k,degree (x,i.val)) ∧
        S (x,k)=(∑ i : Fin k,degree (x,i.val))) ∧
      ∀ x,n x ≤ x.length →
        M x=(∑ i : Fin (n x),∏ k∈Finset.univ.erase i,degree (x,k.val)) := by
  exact ⟨degreePrefixProduct degree,degreePrefixSum degree,resultantDegreeMetadata n degree,
    native_degreePrefixProduct degree hd,native_degreePrefixSum degree hd,
    native_resultantDegreeMetadata n degree hn hd,
    (fun x k hk=>⟨degreePrefixProduct_correct degree x k hk,degreePrefixSum_correct degree x k hk⟩),
    fun x hx=>resultantDegreeMetadata_correct n degree x hx⟩
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma generator_sample_word_lengths {n : ℕ} (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
    (hOutput : C.outputs.length=n+1) :
    n+(n+1)+1≤(generatorSampleWord C xs b).length ∧ 5≤(generatorSampleWord C xs b).length := by
  have hOut := output_count_le_encode C
  rw [hOutput] at hOut
  have hCode : 2≤C.encode.length := by
    simp only [ArithmeticCircuit.encode,encodeList,encodeNat,List.length_append,List.length_cons]
    omega
  simp only [generatorSampleWord,List.length_append,length_frame]
  omega
lemma native_generator_resultant_metadata :
    ∃ (N D B : Word → ℕ) (degree : Word × ℕ → ℕ),
      ComputableTidilyInPolyTime N encBits encNat ∧
      ComputableTidilyInPolyTime D encBits encNat ∧
      ComputableTidilyInPolyTime B encBits encNat ∧
      ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length=n+1),ValidCircuit .rational C →
        let x := generatorSampleWord C xs b
        let delta := 2^(C.gates.length+1)
        N x=n+(n+1) ∧ D x=delta ∧
        (∀ i,i<n+(n+1) → degree (x,i)=delta) ∧ degree (x,n+(n+1))=2 ∧
        N x+1≤x.length ∧ 5≤x.length ∧
        (b+(n+(n+1))+1)*(∑ i : Fin (n+(n+1)+1),
          ∏ q∈Finset.univ.erase i,Fin.lastCases 2 (fun _ : Fin (n+(n+1)) => delta) q)<B x := by
  obtain ⟨n,D,scalar,hn,hD,hScalar,hData⟩ := native_generator_sample_input_data
  let N := fun x => n x+(n x+1)
  let degree := fun q : Word×ℕ => if q.2<N q.1 then D q.1 else 2
  have hN : ComputableTidilyInPolyTime N encBits encNat :=
    binary_add' hn (binary_add' hn (const 1))
  have hDegree : ComputableTidilyInPolyTime degree (encPair encBits encNat) encNat :=
    ite_decide (binary_lt' (snd encBits encNat) (hN.comp (fst encBits encNat)))
      (hD.comp (fst encBits encNat)) (const 2)
  let NN := fun x => N x+1
  have hNN : ComputableTidilyInPolyTime NN encBits encNat := binary_add' hN (const 1)
  let H := fun x => generatorSampleBlock x+N x+1
  have hH : ComputableTidilyInPolyTime H encBits encNat :=
    binary_add' (binary_add' native_generator_sample_block hN) (const 1)
  let B := fun x => H x*resultantDegreeMetadata NN degree x+1
  have hB : ComputableTidilyInPolyTime B encBits encNat :=
    binary_add' (binary_mul' hH (native_resultantDegreeMetadata NN degree hNN hDegree)) (const 1)
  refine ⟨N,D,B,degree,hN,hD,hB,hDegree,?_⟩
  intro r C xs b hOutput hValid
  dsimp only
  let x := generatorSampleWord C xs b
  obtain ⟨hNv,hDv,hSc⟩ := hData r C xs b hValid
  have hNval : N x=r+(r+1) := by dsimp [N,x];rw [hNv]
  have hDeg (i : ℕ) (hi : i<r+(r+1)) : degree (x,i)=2^(C.gates.length+1) := by
    change (if i<N x then D x else 2)=_
    rw [hNval,if_pos hi]
    exact hDv
  have hLast : degree (x,r+(r+1))=2 := by
    change (if r+(r+1)<N x then D x else 2)=_
    rw [hNval,if_neg (lt_irrefl _)]
  obtain ⟨hLength,hFive⟩ := generator_sample_word_lengths C xs b hOutput
  have hNNlen : NN x≤x.length := by dsimp [NN];rw [hNval];exact hLength
  refine ⟨hNval,hDv,hDeg,hLast,hNNlen,hFive,?_⟩
  have hM : resultantDegreeMetadata NN degree x =
      ∑ i : Fin (r+(r+1)+1),∏ q∈Finset.univ.erase i,degree (x,q.val) := by
    exact (resultantDegreeMetadata_correct NN degree x hNNlen).trans
      (congrArg (fun k : ℕ => ∑ i : Fin k,∏ q∈Finset.univ.erase i,degree (x,q.val))
        (show NN x=r+(r+1)+1 from congrArg (fun k => k+1) hNval))
  have hDF : (fun i : Fin (r+(r+1)+1) => degree (x,i.val))=
      Fin.lastCases 2 (fun _ : Fin (r+(r+1)) => 2^(C.gates.length+1)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.val_last,Fin.lastCases_last] using hLast
    · simpa only [Fin.coe_castSucc,Fin.lastCases_castSucc] using hDeg j.val j.isLt
  have hHval : H x=b+(r+(r+1))+1 := by
    dsimp only [H]
    rw [hNval,generator_sample_word_block]
  change _<H x*resultantDegreeMetadata NN degree x+1
  rw [hHval,hM]
  have hProd : (∑ i : Fin (r+(r+1)+1),∏ q∈Finset.univ.erase i,degree (x,q.val))=
      ∑ i : Fin (r+(r+1)+1),∏ q∈Finset.univ.erase i,
        Fin.lastCases 2 (fun _ : Fin (r+(r+1)) => 2^(C.gates.length+1)) q := by
    simpa only using congrArg (fun f : Fin (r+(r+1)+1) → ℕ =>
      ∑ i : Fin (r+(r+1)+1),∏ q∈Finset.univ.erase i,f q) hDF
  rw [hProd]
  exact Nat.lt_succ_self _
end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def polynomialGateValue (P : CoefficientPresentation) {n : ℕ}
    (prior : List (MvPolynomial (Fin n) P.Field)) : ArithmeticGate n → Option (MvPolynomial (Fin n) P.Field)
  | .variable i => some (MvPolynomial.X i)
  | .constant cs => some (MvPolynomial.C (P.scalar cs))
  | .add a b => do return (← prior[a]?) + (← prior[b]?)
  | .sub a b => do return (← prior[a]?) - (← prior[b]?)
  | .mul a b => do return (← prior[a]?) * (← prior[b]?)
  | .div _ _ => none

noncomputable def polynomialCircuitStep (P : CoefficientPresentation) {n : ℕ}
    (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n) :
    Option (List (MvPolynomial (Fin n) P.Field)) := do
  let prior ← acc
  let value ← polynomialGateValue P prior g
  return prior ++ [value]

noncomputable def polynomialCircuitValues (P : CoefficientPresentation) {n : ℕ}
    (C : ArithmeticCircuit n) : Option (List (MvPolynomial (Fin n) P.Field)) :=
  C.gates.foldl (polynomialCircuitStep P) (some [])

lemma polynomialGateValue_fraction {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (hg : match g with | .div _ _ => False | _ => True) :
    gateValue P (prior.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) g =
      (polynomialGateValue P prior g).map (algebraMap _ (CircuitFunctionField P n)) := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_add]
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_sub]
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [gateValue,polynomialGateValue,List.getElem?_map,ha,hb,map_mul]
  | div a b => exact hg.elim

lemma polynomialCircuitValues_fraction {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    circuitValues P C = (polynomialCircuitValues P C).map
      (List.map (algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n))) := by
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  have hstep (acc : Option (List (MvPolynomial (Fin n) P.Field))) (g : ArithmeticGate n)
      (hg : match g with | .div _ _ => False | _ => True) :
      (do
        let prior ← acc.map (List.map f)
        let value ← gateValue P prior g
        pure (prior ++ [value])) = (polynomialCircuitStep P acc g).map (List.map f) := by
    cases acc with
    | none => rfl
    | some prior =>
      change (gateValue P (prior.map f) g).bind (fun value => some (prior.map f ++ [value])) = _
      rw [polynomialGateValue_fraction P prior g hg]
      cases hval : polynomialGateValue P prior g <;>
        simp [polynomialCircuitStep,hval,f]
  have hfold (gs : List (ArithmeticGate n))
      (hgs : ∀ g ∈ gs, match g with | .div _ _ => False | _ => True)
      (acc : Option (List (MvPolynomial (Fin n) P.Field))) :
      gs.foldl (fun acc g => do
        let prior ← acc
        let value ← gateValue P prior g
        pure (prior ++ [value])) (acc.map (List.map f)) =
      (gs.foldl (polynomialCircuitStep P) acc).map (List.map f) := by
    induction gs generalizing acc with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,List.foldl_cons,hstep acc g (hgs g (by simp))]
      exact ih (fun g hg => hgs g (by simp [hg])) _
  exact hfold C.gates hdf (some [])

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialGateValue_degree {n : ℕ} (P : CoefficientPresentation)
    (prior : List (MvPolynomial (Fin n) P.Field)) (g : ArithmeticGate n)
    (f : MvPolynomial (Fin n) P.Field) (hf : polynomialGateValue P prior g=some f) :
    f.totalDegree ≤ gateFormalDegree (prior.map MvPolynomial.totalDegree) g := by
  cases g with
  | «variable» i =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | «constant» cs =>
    simp only [polynomialGateValue,Option.some.injEq] at hf
    subst f
    simp [gateFormalDegree]
  | add a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_add _ _
  | sub a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_sub _ _
  | mul a b =>
    cases ha : prior[a]? <;> cases hb : prior[b]? <;>
      simp [polynomialGateValue,ha,hb] at hf
    subst f
    simpa [gateFormalDegree,List.getElem?_map,ha,hb] using MvPolynomial.totalDegree_mul _ _
  | div a b => simp [polynomialGateValue] at hf

end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace APSCounting893.Main

lemma list_getD_le_of_forall₂ {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) (i : ℕ) :
    (xs[i]?).getD 0 ≤ (ys[i]?).getD 0 := by
  induction h generalizing i with
  | nil => simp
  | @cons a b xs ys hab htail ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i

lemma gateFormalDegree_mono {n : ℕ} {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys)
    (g : ArithmeticGate n) : gateFormalDegree xs g ≤ gateFormalDegree ys g := by
  cases g with
  | «variable» i => rfl
  | «constant» cs => rfl
  | add a b | sub a b | div a b => exact max_le_max (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)
  | mul a b => exact Nat.add_le_add (list_getD_le_of_forall₂ h a) (list_getD_le_of_forall₂ h b)

end APSCounting893.Main
end Component_27

section Component_28
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma polynomialCircuitFold_none {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n)) :
    gs.foldl (polynomialCircuitStep P) none=none := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change gs.foldl (polynomialCircuitStep P) none=none
    exact ih

lemma polynomialCircuitFold_degrees {n : ℕ} (P : CoefficientPresentation) (gs : List (ArithmeticGate n))
    (prior : List (MvPolynomial (Fin n) P.Field)) (ds : List ℕ)
    (hprior : List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) ds)
    (out : List (MvPolynomial (Fin n) P.Field))
    (hout : gs.foldl (polynomialCircuitStep P) (some prior)=some out) :
    List.Forall₂ (· ≤ ·) (out.map MvPolynomial.totalDegree)
      (gs.foldl (fun ds g => ds++[gateFormalDegree ds g]) ds) := by
  induction gs generalizing prior ds with
  | nil =>
    have heq : prior=out := Option.some.inj hout
    subst out
    exact hprior
  | cons g gs ih =>
    cases hv : polynomialGateValue P prior g with
    | none =>
      have hs : polynomialCircuitStep P (some prior) g=none := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs,polynomialCircuitFold_none] at hout
      cases hout
    | some v =>
      have hs : polynomialCircuitStep P (some prior) g=some (prior++[v]) := by simp [polynomialCircuitStep,hv]
      rw [List.foldl_cons,hs] at hout
      rw [List.foldl_cons]
      apply ih (prior++[v]) (ds++[gateFormalDegree ds g]) ?_ hout
      rw [List.map_append]
      apply List.rel_append hprior
      exact .cons ((polynomialGateValue_degree P prior g v hv).trans (gateFormalDegree_mono hprior g)) .nil

lemma polynomialCircuitValues_degrees {n : ℕ} (P : CoefficientPresentation) (C : ArithmeticCircuit n)
    (prior : List (MvPolynomial (Fin n) P.Field)) (hp : polynomialCircuitValues P C=some prior) :
    List.Forall₂ (· ≤ ·) (prior.map MvPolynomial.totalDegree) (formalDegrees C) :=
  polynomialCircuitFold_degrees P C.gates [] [] .nil prior hp

end APSCounting893.Main
end Component_28

section Component_29
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma circuitPolynomials_eq_of_polynomial_values {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (prior : List (MvPolynomial (Fin n) P.Field))
    (hv : circuitValues P C = some (prior.map (algebraMap _ (CircuitFunctionField P n))))
    (j : Fin C.outputs.length) : circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  classical
  let f := algebraMap (MvPolynomial (Fin n) P.Field) (CircuitFunctionField P n)
  let v := ((circuitValues P C).getD [])[C.outputs[j]]?.getD 0
  let p := (prior[C.outputs[j]]?).getD 0
  have hp : f p=v := by
    dsimp only [v,p]
    rw [hv]
    simp only [Option.getD_some,List.getElem?_map]
    cases hh : prior[C.outputs[j]]? <;> simp [f,hh]
  have hex : ∃ p : MvPolynomial (Fin n) P.Field, f p=v := ⟨p,hp⟩
  have hchosen : f (circuitPolynomials P C j)=v := by
    unfold circuitPolynomials
    dsimp only
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  exact (IsFractionRing.injective _ _) (hchosen.trans hp.symm)

lemma polynomialCircuitValues_exists_of_valid_divisionFree {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True) :
    ∃ prior : List (MvPolynomial (Fin n) P.Field), polynomialCircuitValues P C=some prior ∧
      ∀ j : Fin C.outputs.length, circuitPolynomials P C j=(prior[C.outputs[j]]?).getD 0 := by
  have hv:=polynomialCircuitValues_fraction P C hdf
  obtain ⟨values,hvalues,_⟩:=hvalid.2
  cases hp : polynomialCircuitValues P C with
  | none => rw [hp,Option.map_none,hvalues] at hv;cases hv
  | some prior =>
    refine ⟨prior,rfl,?_⟩
    have heq : circuitValues P C=some (prior.map (algebraMap _ (CircuitFunctionField P n))) := by
      simpa only [hp,Option.map_some] using hv
    exact circuitPolynomials_eq_of_polynomial_values P C prior heq

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main
lemma coefficientMap_totalDegree_le {K L σ : Type} [CommSemiring K] [CommSemiring L]
    (f : K →+* L) (p : MvPolynomial σ K) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  exact Finset.sup_mono (MvPolynomial.support_map_subset f p)
end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma divisionFree_circuitPolynomials_totalDegree_le {n : ℕ} (P : CoefficientPresentation)
    (C : ArithmeticCircuit n) (hvalid : ValidCircuit P C)
    (hdf : ∀ g ∈ C.gates, match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) : (circuitPolynomials P C j).totalDegree≤outputFormalDegree C j := by
  obtain ⟨prior,hp,hchosen⟩:=polynomialCircuitValues_exists_of_valid_divisionFree P C hvalid hdf
  rw [hchosen j]
  have hh:=list_getD_le_of_forall₂ (polynomialCircuitValues_degrees P C prior hp) C.outputs[j]
  change _≤((formalDegrees C)[C.outputs[j]]?).getD 0
  cases ha : prior[C.outputs[j]]? <;>
    simpa only [List.getElem?_map,ha,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,MvPolynomial.totalDegree_zero] using hh

lemma ReducedCircuit.output_degree_le (I : ReducedCircuit) (j : Fin (I.n+1)) :
    (I.rawMap.F j).totalDegree ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j)) := by
  have hh:=divisionFree_circuitPolynomials_totalDegree_le .rational I.C I.valid I.divisionFree (Fin.cast I.outputCount.symm j)
  have hm := (coefficientMap_totalDegree_le (algebraMap ℚ ℂ) (circuitPolynomials .rational I.C (Fin.cast I.outputCount.symm j))).trans hh
  change _ ≤ max 1 (outputFormalDegree I.C (Fin.cast I.outputCount.symm j))
  exact hm.trans (le_max_right _ _)

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace APSCounting893.Main

lemma natList_getD_bound (xs : List ℕ) (M : ℕ) (h : ∀ d ∈ xs,d≤M) (i : ℕ) : (xs[i]?).getD 0≤M := by
  cases hi : xs[i]? with
  | none => simp [hi]
  | some v => simpa only [hi,Option.getD_some] using h v (List.mem_of_getElem? hi)

lemma gateFormalDegree_le_double {n : ℕ} (xs : List ℕ) (M : ℕ) (hM : 1≤M)
    (h : ∀ d ∈ xs,d≤M) (g : ArithmeticGate n) : gateFormalDegree xs g≤2*M := by
  cases g with
  | «variable» i => change 1≤2*M;omega
  | «constant» cs => exact Nat.zero_le _
  | add a b | sub a b | div a b =>
    exact (max_le (natList_getD_bound xs M h a) (natList_getD_bound xs M h b)).trans (by omega)
  | mul a b =>
    have ha:=natList_getD_bound xs M h a
    have hb:=natList_getD_bound xs M h b
    change (xs[a]?).getD 0+(xs[b]?).getD 0≤2*M
    omega

lemma formalDegree_fold_bound {n : ℕ} (gs : List (ArithmeticGate n)) (xs : List ℕ) (M : ℕ)
    (hM : 1≤M) (h : ∀ d ∈ xs,d≤M) :
    ∀ d ∈ gs.foldl (fun xs g => xs++[gateFormalDegree xs g]) xs,d≤2^gs.length*M := by
  induction gs generalizing xs M with
  | nil => simpa using h
  | cons g gs ih =>
    have hnew : ∀ d ∈ xs++[gateFormalDegree xs g],d≤2*M := by
      intro d hd
      rcases List.mem_append.mp hd with hd|hd
      · exact (h d hd).trans (by omega)
      · have heq : d=gateFormalDegree xs g := by simpa using hd
        rw [heq]
        exact gateFormalDegree_le_double xs M hM h g
    intro d hd
    have hh:=ih (xs++[gateFormalDegree xs g]) (2*M) (by omega) hnew d hd
    simpa [pow_succ,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hh

lemma formalDegrees_entry_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (i : ℕ) :
    ((formalDegrees C)[i]?).getD 0≤2^C.gates.length := by
  apply natList_getD_bound
  simpa only [formalDegrees,mul_one] using formalDegree_fold_bound C.gates [] 1 le_rfl (by simp)

lemma outputFormalDegree_le_exponential {n : ℕ} (C : ArithmeticCircuit n) (j : Fin C.outputs.length) :
    outputFormalDegree C j≤2^C.gates.length := formalDegrees_entry_le_exponential C C.outputs[j]

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma generator_integer_lift_degree {n : ℕ} (C : ArithmeticCircuit n)
    (hValid : ValidCircuit .rational C)
    (hNoDiv : ∀ g∈C.gates,match g with | .div _ _ => False | _ => True)
    (j : Fin C.outputs.length) (F : MvPolynomial (Fin n) ℤ)
    (hF : MvPolynomial.map (Int.castRingHom ℚ) F=circuitPolynomials .rational C j) :
    F.totalDegree≤2^(C.gates.length+1) := by
  have hBound := (divisionFree_circuitPolynomials_totalDegree_le .rational C hValid hNoDiv j).trans
    (outputFormalDegree_le_exponential C j)
  change (circuitPolynomials .rational C j : MvPolynomial (Fin n) ℚ).totalDegree≤2^C.gates.length at hBound
  have hBound' : F.totalDegree≤2^C.gates.length := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_le
    intro e he
    have hNe : (circuitPolynomials .rational C j : MvPolynomial (Fin n) ℚ).coeff e≠0 := by
      have hEq := congrArg (fun q : MvPolynomial (Fin n) ℚ => q.coeff e) hF
      have hMapNe : (MvPolynomial.map (Int.castRingHom ℚ) F).coeff e≠0 := by
        rw [MvPolynomial.coeff_map]
        exact (map_ne_zero_iff (Int.castRingHom ℚ) Int.cast_injective).mpr
          (MvPolynomial.mem_support_iff.mp he)
      intro hz
      exact hMapNe (hEq.trans hz)
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hNe)).trans hBound
  exact hBound'.trans (Nat.pow_le_pow_right (by omega) (by omega))
end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def universalResultantSystem : ResultantVNP.ResultantSystem where
  res:=universalResultant
  spec:=by
    intro n d hn hd
    cases n with
    | zero => omega
    | succ n => exact Classical.epsilon_spec (normalized_resultant_foundation d hd).1

lemma universalResultant_homogeneous {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i) :
    (universalResultant d).IsHomogeneous (∑ i,∏ j ∈ Finset.univ.erase i,d j) :=
  (ResultantVNP.lemma_2_2 universalResultantSystem (by omega) d hd).2.2.1

lemma universalResultant_totalDegree_le {n : ℕ} (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i) :
    (universalResultant d).totalDegree ≤ ∑ i,∏ j ∈ Finset.univ.erase i,d j := by
  have hh:=universalResultant_homogeneous d hd
  exact hh.totalDegree_le

end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial

def AuxiliaryCoefficientDegree {K σ τ : Type} [CommRing K]
    (p : MvPolynomial σ (MvPolynomial τ K)) (D : ℕ) : Prop :=
  ∀ e,(p.coeff e).totalDegree ≤ D

lemma AuxiliaryCoefficientDegree.mono {K σ τ : Type} [CommRing K]
    {p : MvPolynomial σ (MvPolynomial τ K)} {D E : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (hDE : D ≤ E) : AuxiliaryCoefficientDegree p E :=
  fun e => (hp e).trans hDE

lemma AuxiliaryCoefficientDegree.zero {K σ τ : Type} [CommRing K] (D : ℕ) :
    AuxiliaryCoefficientDegree (0 : MvPolynomial σ (MvPolynomial τ K)) D := by intro e;simp

lemma AuxiliaryCoefficientDegree.one {K σ τ : Type} [CommRing K] :
    AuxiliaryCoefficientDegree (1 : MvPolynomial σ (MvPolynomial τ K)) 0 := by
  intro e
  classical
  simp only [MvPolynomial.coeff_one]
  split_ifs <;> simp

lemma AuxiliaryCoefficientDegree.add {K σ τ : Type} [CommRing K]
    {p q : MvPolynomial σ (MvPolynomial τ K)} {D : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (hq : AuxiliaryCoefficientDegree q D) :
    AuxiliaryCoefficientDegree (p+q) D := by
  intro e
  rw [coeff_add]
  exact (totalDegree_add _ _).trans (max_le (hp e) (hq e))

lemma AuxiliaryCoefficientDegree.sub {K σ τ : Type} [CommRing K]
    {p q : MvPolynomial σ (MvPolynomial τ K)} {D : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (hq : AuxiliaryCoefficientDegree q D) :
    AuxiliaryCoefficientDegree (p-q) D := by
  intro e
  rw [coeff_sub]
  exact (totalDegree_sub _ _).trans (max_le (hp e) (hq e))

lemma AuxiliaryCoefficientDegree.mul {K σ τ : Type} [CommRing K]
    {p q : MvPolynomial σ (MvPolynomial τ K)} {D E : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (hq : AuxiliaryCoefficientDegree q E) :
    AuxiliaryCoefficientDegree (p*q) (D+E) := by
  classical
  intro e
  rw [coeff_mul]
  apply totalDegree_finsetSum_le
  intro ab hab
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hp ab.1) (hq ab.2))

lemma AuxiliaryCoefficientDegree.pow {K σ τ : Type} [CommRing K]
    {p : MvPolynomial σ (MvPolynomial τ K)} {D : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (r : ℕ) : AuxiliaryCoefficientDegree (p^r) (D*r) := by
  induction r with
  | zero => simpa using (AuxiliaryCoefficientDegree.one (K:=K) (σ:=σ) (τ:=τ))
  | succ r ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul hp

lemma AuxiliaryCoefficientDegree.sum {K σ τ ι : Type} [CommRing K]
    (s : Finset ι) (f : ι → MvPolynomial σ (MvPolynomial τ K)) (D : ℕ)
    (hf : ∀ i ∈ s,AuxiliaryCoefficientDegree (f i) D) :
    AuxiliaryCoefficientDegree (∑ i ∈ s,f i) D := by
  classical
  intro e
  rw [coeff_sum]
  exact totalDegree_finsetSum_le (fun i hi => hf i hi e)

lemma AuxiliaryCoefficientDegree.monomial {K σ τ : Type} [CommRing K]
    (e : σ →₀ ℕ) (a : MvPolynomial τ K) :
    AuxiliaryCoefficientDegree (monomial e a) a.totalDegree := by
  classical
  intro f
  simp only [coeff_monomial]
  split_ifs <;> simp

lemma AuxiliaryCoefficientDegree.C {K σ τ : Type} [CommRing K] (a : MvPolynomial τ K) :
    AuxiliaryCoefficientDegree (C a : MvPolynomial σ (MvPolynomial τ K)) a.totalDegree := by
  exact AuxiliaryCoefficientDegree.monomial 0 a

lemma AuxiliaryCoefficientDegree.X {K σ τ : Type} [CommRing K] (i : σ) :
    AuxiliaryCoefficientDegree (X i : MvPolynomial σ (MvPolynomial τ K)) 0 := by
  simpa only [MvPolynomial.X,totalDegree_one] using
    AuxiliaryCoefficientDegree.monomial (Finsupp.single i 1) (1 : MvPolynomial τ K)

lemma AuxiliaryCoefficientDegree.map_C {K σ τ : Type} [CommRing K] (p : MvPolynomial σ K) :
    AuxiliaryCoefficientDegree (MvPolynomial.map MvPolynomial.C p : MvPolynomial σ (MvPolynomial τ K)) 0 := by
  intro e
  simp [coeff_map]

lemma AuxiliaryCoefficientDegree.homogenize {K τ : Type} [CommRing K] {n : ℕ}
    {p : MvPolynomial (Fin n) (MvPolynomial τ K)} {D : ℕ}
    (hp : AuxiliaryCoefficientDegree p D) (r : ℕ) :
    AuxiliaryCoefficientDegree (homogenizeAll r p) D := by
  apply AuxiliaryCoefficientDegree.sum
  intro e he
  exact (AuxiliaryCoefficientDegree.monomial _ _).mono (hp e)

end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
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

lemma homogeneousResultant_auxiliary_degree {K τ : Type} [CommRing K] {n : ℕ}
    (d : Fin (n+1) → ℕ) (hd : ∀ i,0 < d i)
    (G : Fin (n+1) → MvPolynomial (Fin (n+1)) (MvPolynomial τ K)) (D : ℕ)
    (hG : ∀ i,AuxiliaryCoefficientDegree (G i) D) :
    (homogeneousResultant d G).totalDegree ≤ D*(∑ i,∏ j ∈ Finset.univ.erase i,d j) := by
  have hf : (Int.castRingHom (MvPolynomial τ K))=
      MvPolynomial.C.comp (Int.castRingHom K) := by ext z;simp
  unfold homogeneousResultant
  rw [hf]
  apply (totalDegree_eval₂_bounded_types (Int.castRingHom K)
    (fun v : ResultantVNP.CoeffVar d => (G v.1).coeff v.2.val) D
    (fun v => hG v.1 v.2.val) (universalResultant d)).trans
  exact Nat.mul_le_mul_left D (universalResultant_totalDegree_le d hd)

end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial

lemma auxiliaryEquation_coefficient_degree {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K) (i : Fin (n+(n+1))) :
    AuxiliaryCoefficientDegree (τ:=Fin 4) (auxiliaryEquation F c alpha i) 1 := by
  unfold auxiliaryEquation
  generalize Fin.cast (Nat.add_comm _ _) i=j
  refine Fin.addCases ?_ ?_ j
  · intro j
    simp only [Fin.addCases_left]
    have hf : AuxiliaryCoefficientDegree (τ:=Fin 4)
        (MvPolynomial.rename (fun i : Fin n => i.castAdd (n+1)) (MvPolynomial.map C (F j))) 0 := by
      rw [←MvPolynomial.map_rename]
      exact AuxiliaryCoefficientDegree.map_C _
    exact ((AuxiliaryCoefficientDegree.X _).sub hf).mono (by omega)
  · intro j
    simp only [Fin.addCases_right]
    have hc : AuxiliaryCoefficientDegree (τ:=Fin 4)
        (C (C (c j)) : MvPolynomial (Fin (n+(n+1))) (MvPolynomial (Fin 4) K)) 0 := by
      simpa only [totalDegree_C] using AuxiliaryCoefficientDegree.C (σ:=Fin (n+(n+1))) (C (c j))
    have hfirst : AuxiliaryCoefficientDegree (τ:=Fin 4)
        (X (j.castSucc.natAdd n) - C (C (c j))*X ((Fin.last n).natAdd n)) 0 := by
      exact (AuxiliaryCoefficientDegree.X _).sub (by simpa using hc.mul (AuxiliaryCoefficientDegree.X _))
    have hlast : AuxiliaryCoefficientDegree (τ:=Fin 4)
        (C (C (alpha j)*X 2) : MvPolynomial (Fin (n+(n+1))) (MvPolynomial (Fin 4) K)) 1 := by
      apply (AuxiliaryCoefficientDegree.C _).mono
      exact (totalDegree_mul _ _).trans (by simp)
    exact (hfirst.mono (by omega)).sub hlast

lemma auxiliaryPerturbedEquation_coefficient_degree {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (d : Fin (n+(n+1)) → ℕ) (i : Fin (n+(n+1))) :
    AuxiliaryCoefficientDegree (τ:=Fin 4) (auxiliaryPerturbedEquation F c alpha d i) 1 := by
  have hfirst := (auxiliaryEquation_coefficient_degree F c alpha i).homogenize (d i)
  have heps : AuxiliaryCoefficientDegree (τ:=Fin 4)
      (C (X 0) : MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) K)) 1 := by
    simpa using AuxiliaryCoefficientDegree.C (σ:=Fin (n+(n+1)+1)) (X (0 : Fin 4) : MvPolynomial (Fin 4) K)
  have hx : AuxiliaryCoefficientDegree (τ:=Fin 4)
      (X i.succ ^ d i : MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 4) K)) 0 := by
    simpa using (AuxiliaryCoefficientDegree.X (K:=K) (τ:=Fin 4) i.succ).pow (d i)
  exact hfirst.add (by simpa using heps.mul hx)

lemma auxiliaryHForm_coefficient_degree {K : Type} [CommRing K] [Nontrivial K] {n : ℕ}
    (lambda : Fin (n+1) → K) :
    AuxiliaryCoefficientDegree (τ:=Fin 4) (auxiliaryHForm lambda) (n+(n+1)) := by
  let N := n+(n+1)
  have hN : 1 ≤ N := by dsimp [N];omega
  have hx (j : Fin (N+1)) (r : ℕ) :
      AuxiliaryCoefficientDegree (τ:=Fin 4) (X j^r : MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 4) K)) 0 := by
    simpa using (AuxiliaryCoefficientDegree.X (K:=K) (τ:=Fin 4) j).pow r
  have ht : AuxiliaryCoefficientDegree (τ:=Fin 4)
      (C (X 3)*X 0^2 : MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 4) K)) 1 := by
    have hc : AuxiliaryCoefficientDegree (τ:=Fin 4) (C (X 3) : MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 4) K)) 1 := by
      simpa using AuxiliaryCoefficientDegree.C (σ:=Fin (N+1)) (X (3 : Fin 4) : MvPolynomial (Fin 4) K)
    simpa using hc.mul (hx 0 2)
  have hm : AuxiliaryCoefficientDegree (τ:=Fin 4)
      (∑ j : Fin (n+1),C (C (lambda j))*X (j.natAdd n).succ) 0 := by
    apply AuxiliaryCoefficientDegree.sum
    intro j _
    have hc : AuxiliaryCoefficientDegree (τ:=Fin 4)
        (C (C (lambda j)) : MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 4) K)) 0 := by
      simpa only [totalDegree_C] using AuxiliaryCoefficientDegree.C (σ:=Fin (N+1)) (C (lambda j))
    simpa using hc.mul (AuxiliaryCoefficientDegree.X _)
  have hw : AuxiliaryCoefficientDegree (τ:=Fin 4)
      (∑ j : Fin N,C (X 1^(j.val+1))*X j.succ^2 : MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 4) K)) N := by
    apply AuxiliaryCoefficientDegree.sum
    intro j _
    have hc : AuxiliaryCoefficientDegree (τ:=Fin 4)
        (C (X 1^(j.val+1)) : MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 4) K)) (j.val+1) := by
      apply (AuxiliaryCoefficientDegree.C _).mono
      exact (totalDegree_pow _ _).trans (by simp)
    have hp : AuxiliaryCoefficientDegree (τ:=Fin 4)
        (C (X 1^(j.val+1))*X j.succ^2 : MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 4) K)) (j.val+1) := by
      simpa using hc.mul (hx j.succ 2)
    exact hp.mono (by have := j.isLt;omega)
  unfold auxiliaryHForm
  apply ((ht.mono hN).sub ?_).add hw
  have hp : AuxiliaryCoefficientDegree (τ:=Fin 4)
      (X 0*(∑ j : Fin (n+1),C (C (lambda j))*X (j.natAdd n).succ)) 0 := by
    simpa using (AuxiliaryCoefficientDegree.X (K:=K) (τ:=Fin 4) (0 : Fin (N+1))).mul hm
  exact hp.mono (by omega)

end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma auxiliary_resultant_degree_sum_bound {K : Type} [CommRing K] {n : ℕ}
    (F : Fin (n+1) → MvPolynomial (Fin n) K) (c alpha : Fin n → K)
    (lam : Fin (n+1) → K) (d : Fin (n+(n+1)) → ℕ) (hPos : ∀ i,0<d i) :
    (auxiliaryResultant F c alpha lam d).totalDegree≤
      (n+(n+1))*(∑ i : Fin (n+(n+1)+1),∏ j∈Finset.univ.erase i,Fin.lastCases 2 d j) := by
  classical
  cases subsingleton_or_nontrivial K with
  | inl h =>
    letI := h
    have hz : auxiliaryResultant F c alpha lam d=0 := Subsingleton.elim _ _
    simp only [hz,MvPolynomial.totalDegree_zero,Nat.zero_le]
  | inr h =>
    letI := h
    let N := n+(n+1)
    let deg : Fin (N+1) → ℕ := Fin.lastCases 2 d
    have hDeg (i : Fin (N+1)) : 0<deg i := by
      refine Fin.lastCases (by simp [deg]) (fun j => ?_) i
      simpa only [deg,Fin.lastCases_castSucc] using hPos j
    let G : Fin (N+1) → MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 4) K) :=
      Fin.lastCases (auxiliaryHForm lam) (auxiliaryPerturbedEquation F c alpha d)
    have hForms (i : Fin (N+1)) : AuxiliaryCoefficientDegree (G i) N := by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [G,Fin.lastCases_last] using auxiliaryHForm_coefficient_degree lam
      · simp only [G,Fin.lastCases_castSucc]
        exact (auxiliaryPerturbedEquation_coefficient_degree F c alpha d j).mono (by dsimp [N];omega)
    have hRes := homogeneousResultant_auxiliary_degree (K:=K) (τ:=Fin 4) (n:=N) deg hDeg G N hForms
    exact hRes
end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n<w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false<w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_39

section Component_40
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1≤p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1≤p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_40

section Component_41
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma unaryPrefix_append_injective (a b : ℕ) (u v : Word)
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hab, huv⟩ := ih b h
          exact ⟨congrArg Nat.succ hab, huv⟩

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

lemma encodeNat_append_injective (a b : ℕ) (u v : Word)
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  have hh : List.replicate a.bits.length true ++ false :: (a.bits ++ u) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ v) := by
    simpa only [encodeNat, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  obtain ⟨hlen, hsuffix⟩ := unaryPrefix_append_injective _ _ _ _ hh
  have hbits : a.bits = b.bits := by
    have ht := congrArg (List.take a.bits.length) hsuffix
    rw [List.take_left] at ht
    rwa [hlen, List.take_left] at ht
  have hab : a = b := by
    have ht := congrArg (List.foldr Nat.bit 0) hbits
    simpa only [nat_bits_fold] using ht
  subst b
  exact ⟨rfl, List.append_cancel_left hsuffix⟩

lemma encodeNatList_append_injective (l l' : List ℕ) (u v : Word)
    (h : encodeList encodeNat l ++ u = encodeList encodeNat l' ++ v) : l = l' ∧ u = v := by
  have hh : encodeNat l.length ++ (l.flatMap encodeNat ++ u) =
      encodeNat l'.length ++ (l'.flatMap encodeNat ++ v) := by simpa only [encodeList, List.append_assoc] using h
  obtain ⟨hlen, hsuffix⟩ := encodeNat_append_injective _ _ _ _ hh
  clear h hh
  induction l generalizing l' with
  | nil =>
      have hl' : l' = [] := List.length_eq_zero_iff.mp hlen.symm
      subst l'
      exact ⟨rfl, hsuffix⟩
  | cons a l ih =>
      cases l' with
      | nil => simp at hlen
      | cons b l' =>
          have hh : encodeNat a ++ (l.flatMap encodeNat ++ u) =
              encodeNat b ++ (l'.flatMap encodeNat ++ v) := by
            simpa only [List.flatMap_cons, List.append_assoc] using hsuffix
          obtain ⟨hab, hs⟩ := encodeNat_append_injective _ _ _ _ hh
          obtain ⟨hll, huv⟩ := ih l' (Nat.succ.inj hlen) hs
          exact ⟨congrArg₂ List.cons hab hll, huv⟩

lemma coefficientPart_append_injective (p p' : CoefficientPart) (u v : Word)
    (h : p.encode ++ u = p'.encode ++ v) : p = p' ∧ u = v := by
  cases p <;> cases p' <;> simp_all [CoefficientPart.encode]

lemma coefficientQuery_injective {k : ℕ}
    (x x' : Word) (e e' : Fin (k + 1) →₀ ℕ) (part part' : CoefficientPart) (q q' : ℕ)
    (h : coefficientQuery x e part q = coefficientQuery x' e' part' q') :
    x = x' ∧ e = e' ∧ part = part' ∧ q = q' := by
  have hh := encodeNat_append_injective x.length x'.length
    (x ++ encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q)
    (x' ++ encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q')
    (by simpa only [coefficientQuery, List.append_assoc] using h)
  have hx : x = x' := by
    have ht := congrArg (List.take x.length) hh.2
    simp only [List.append_assoc] at ht
    rw [List.take_left] at ht
    rwa [hh.1, List.take_left] at ht
  subst x'
  have hs := List.append_cancel_left (show
    x ++ (encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q) =
    x ++ (encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q') from
      by simpa only [List.append_assoc] using hh.2)
  obtain ⟨helist, hs⟩ := encodeNatList_append_injective _ _
    (part.encode ++ encodeNat q) (part'.encode ++ encodeNat q')
    (by simpa only [List.append_assoc] using hs)
  have he : e = e' := by
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective helist) i
  obtain ⟨hpart, hq⟩ := coefficientPart_append_injective _ _ _ _ hs
  have hq' : q = q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl, he, hpart, hq'⟩

lemma coefficientBitLanguage_query_iff {k : ℕ} (rho : CoefficientRepresentation k)
    (x : Word) (e : Fin (k + 1) →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    CoefficientBitLanguage rho (coefficientQuery x e part q) ↔ representationBit (rho x e) part q = true := by
  constructor
  · rintro ⟨x', e', part', q', h, hb⟩
    obtain ⟨hx, he, hp, hq⟩ := coefficientQuery_injective _ _ _ _ _ _ _ _ h
    subst x'; subst e'; subst part'; subst q'
    exact hb
  · intro h
    exact ⟨x, e, part, q, rfl, h⟩

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

def incrementBits : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementBits w

lemma incrementBits_length_le (w : Word) : (incrementBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrementBits] <;> omega

lemma incrementBits_nat_bits (n : ℕ) : incrementBits n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false hn]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [heq, Nat.bits_append_bit n true (by intro; rfl)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true hn]
          change false :: incrementBits n.bits = _
          rw [ih]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by simp [Nat.bit_val]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by intro h; omega)]

lemma incrementBits_ne_nil (w : Word) : incrementBits w ≠ [] := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [incrementBits]

lemma canonicalBits_tail (b : Bool) (w : Word) (h : canonicalBits (b :: w) = true) :
    canonicalBits w = true := by
  cases w <;> simpa [canonicalBits] using h

lemma bitsValue_pos_of_canonical {w : Word} (h : canonicalBits w = true) (hne : w ≠ []) :
    0 < bitsValue w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons b w ih =>
      cases w with
      | nil =>
          have hb : b = true := h
          subst b
          decide
      | cons c w =>
          have ht : 0 < bitsValue (c :: w) := ih (canonicalBits_tail b _ h) (by simp)
          cases b <;> simp only [bitsValue, List.foldr_cons, Nat.bit_val] at ht ⊢ <;> omega

lemma bitsValue_bits_of_canonical (w : Word) (h : canonicalBits w = true) :
    (bitsValue w).bits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hw := canonicalBits_tail b w h
      change (Nat.bit b (bitsValue w)).bits = b :: w
      rw [Nat.bits_append_bit (bitsValue w) b]
      · rw [ih hw]
      · intro hn
        by_cases hz : w = []
        · subst w
          exact h
        · exact ((bitsValue_pos_of_canonical hw hz).ne' hn).elim

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

lemma canonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w ++ [b]) = b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons c w => exact ih

lemma canonicalBits_eq_reverse_headD (w : Word) : canonicalBits w = w.reverse.headD true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [canonicalBits_append_singleton]

lemma nat_bits_reverse_head (n : ℕ) : n.bits.reverse.headD true = true := by
  rw [← canonicalBits_eq_reverse_headD, canonicalBits_nat_bits]

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma readUnary_inverse (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w = List.replicate k true ++ false :: rest := by
  induction w generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b w ih =>
      cases b with
      | false =>
          have heq : (0, w) = (k, rest) := by simpa [readUnary] using h
          cases heq
          rfl
      | true =>
          cases hw : readUnary w with
          | none => simp [readUnary, hw] at h
          | some p =>
              have heq : (p.1 + 1, p.2) = (k, rest) := by simpa [readUnary, hw] using h
              obtain ⟨hk, hr⟩ := Prod.mk.inj heq
              subst k
              rw [← hr, ih p.1 p.2 hw]
              simp [List.replicate_succ]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

lemma decodeNat_inverse (w : Word) (n : ℕ) (rest : Word) (h : decodeNat w = some (n, rest)) :
    w = encodeNat n ++ rest := by
  cases hu : readUnary w with
  | none => simp [decodeNat, hu] at h
  | some p =>
      have hw := readUnary_inverse w p.1 p.2 hu
      by_cases hlen : p.1 ≤ p.2.length
      · by_cases hc : canonicalBits (p.2.take p.1) = true
        · have heq : (bitsValue (p.2.take p.1), p.2.drop p.1) = (n, rest) := by
            simpa [decodeNat, hu, hlen, hc] using h
          obtain ⟨hn, hr⟩ := Prod.mk.inj heq
          have hb : n.bits = p.2.take p.1 := by rw [← hn]; exact bitsValue_bits_of_canonical _ hc
          have hk : n.bits.length = p.1 := by rw [hb, List.length_take, Nat.min_eq_left hlen]
          rw [hw]
          simp only [encodeNat, hk]
          rw [hb, ← hr]
          simp [List.append_assoc]
        · simp [decodeNat, hu, hlen, hc] at h
      · simp [decodeNat, hu, hlen] at h

lemma readUnary_none_iff (w : Word) : readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
      cases b with
      | false => simp [readUnary, List.replicate_succ]
      | true => simpa [readUnary, List.replicate_succ] using ih

lemma readUnary_length (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w.length = k + 1 + rest.length := by
  rw [readUnary_inverse w k rest h]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end APSCounting893.Main
end CodecPart_2
end Component_42

section Component_43
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeSignedNat : ComputableTidilyInPolyTime decodeSignedNat encBits
    (encOption (encPair (encPair encBool encNat) encBits)) := by
  have htail:=bitsDropWithInput (id' (encIn:=encBits)) (const 1)
  have hvalue:=native_decodeNat.comp htail
  have hword:=fst encBits (encPair encNat encBits)
  have hparsed:=snd encBits (encPair encNat encBits)
  have hsign:=bitsGetDWithInput hword (const 0) false
  have hnumber:=(fst encNat encBits).comp hparsed
  have hrest:=(snd encNat encBits).comp hparsed
  have hbody:=(optionSome (encPair (encPair encBool encNat) encBits)).comp ((hsign.prod hnumber).prod hrest)
  have hh:=optionElimWithInput (body:=fun (w : Word) (p : ℕ × Word)=>some ((w.getD 0 false,p.1),p.2))
    hvalue (const (none : Option ((Bool × ℕ) × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decodeSignedNat
  dsimp only [Function.comp_apply]
  cases decodeNat (w.drop 1) <;> rfl

lemma decodeSignedNat_encodeInt (z : ℤ) (rest : Word) :
    decodeSignedNat (encodeInt z++rest)=some ((decide (z<0),z.natAbs),rest) := by
  simp [decodeSignedNat,encodeInt,decodeNat_code]

end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderBind {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : α → Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime (fun p : α × Word=>db p.1 p.2)
      (encPair encA encBits) (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderBind da db) encBits (encOption (encPair encB encBits)) := by
  have hbody:=hb.comp (snd encBits (encPair encA encBits))
  exact optionElimWithInput (body:=fun (_ : Word) (p : α × Word)=>db p.1 p.2)
    ha (const (none : Option (β × Word))) hbody


lemma native_decoderPair {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (da : Word → Option (α × Word)) (db : Word → Option (β × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hb : ComputableTidilyInPolyTime db encBits (encOption (encPair encB encBits))) :
    ComputableTidilyInPolyTime (decoderPair da db) encBits (encOption (encPair (encPair encA encB) encBits)) := by
  have hvalue:=hb.comp (snd encA encBits)
  have hsaved:=fst (encPair encA encBits) (encPair encB encBits)
  have hparsed:=snd (encPair encA encBits) (encPair encB encBits)
  have hleft:=(fst encA encBits).comp hsaved
  have hright:=(fst encB encBits).comp hparsed
  have hrest:=(snd encB encBits).comp hparsed
  have hsome:=(optionSome (encPair (encPair encA encB) encBits)).comp ((hleft.prod hright).prod hrest)
  have hinner:=optionElimWithInput
    (body:=fun (saved : α × Word) (p : β × Word)=>some ((saved.1,p.1),p.2))
    hvalue (const (none : Option ((α × β) × Word))) hsome
  exact native_decoderBind encA (encPair encA encB) da _ ha hinner

lemma decoderPair_success {α β : Type} (da : Word → Option (α × Word))
    (db : Word → Option (β × Word)) (w rest rest' : Word) (a : α) (b : β)
    (ha : da w=some (a,rest)) (hb : db rest=some (b,rest')) :
    decoderPair da db w=some ((a,b),rest') := by
  simp [decoderPair,decoderBind,ha,hb]

end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeRawRational : ComputableTidilyInPolyTime decodeRawRational encBits
    (encOption (encPair (encPair (encPair encBool encNat) encNat) encBits)) :=
  native_decoderPair (encPair encBool encNat) encNat decodeSignedNat decodeNat native_decodeSignedNat native_decodeNat

lemma decodeRawRational_encodeRat (q : ℚ) (rest : Word) :
    decodeRawRational (encodeRat q++rest)=some (((decide (q.num<0),q.num.natAbs),q.den),rest) := by
  apply decoderPair_success decodeSignedNat decodeNat _ (encodeNat q.den++rest) rest _ _
  · simpa [encodeRat,List.append_assoc] using decodeSignedNat_encodeInt q.num (encodeNat q.den++rest)
  · exact decodeNat_code q.den rest

end APSCounting893.Main
end Component_45

section Component_46
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderManyStep {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime
      (fun p : (ℕ × Word) × ManyState α => decoderManyStep da p.1 p.2)
      (encPair (encPair encNat encBits) (encOption (encPair (encList encA) encBits)))
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := (fst (encPair encI (encOption encS)) encS).fst'
  have hs := snd (encPair encI (encOption encS)) encS
  have hacc := hs.fst'
  have hcursor := hs.snd'
  have hcount := hi.fst'
  have hlimit := length_bits.comp hi.snd'
  have hparse := ha.comp (bitsTakeWithInput hcursor hlimit)
  have hsaved := fst (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hparsed := snd (encPair (encPair encI (encOption encS)) encS) (encPair encA encBits)
  have hnewacc := cons' hparsed.fst' (hacc.comp hsaved)
  have hnew := (optionSome encS).comp (hnewacc.prod hparsed.snd')
  have hbody := optionElimWithInput
    (body := fun (saved : ((ℕ × Word) × ManyState α) × (List α × Word))
      (p : α × Word) => some (p.1 :: saved.2.1,p.2))
    hparse (const (none : ManyState α)) hnew
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hacc)) hcount
  have hkeep := (optionSome encS).comp hs
  have hinner := hguard.ite_decide hkeep hbody
  exact optionElimWithInput
    (body := fun (p : (ℕ × Word) × ManyState α) (s : List α × Word) =>
      if s.1.length = p.1.1 then some s
      else (da (s.2.take p.1.2.length)).elim none fun q => some (q.1 :: s.1,q.2))
    (snd encI (encOption encS)) (const (none : ManyState α)) hinner

end APSCounting893.Main
end Component_46

section Component_47
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma decoderManyStep_growth {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word)) (c d : ℕ)
    (hsize : ∀ w, (encOption (encPair encA encBits) (da w)).length ≤ c*(w.length+1)^d)
    (input : ℕ × Word) (state : ManyState α) :
    (encOption (encPair (encList encA) encBits) (decoderManyStep da input state)).length ≤
      (encOption (encPair (encList encA) encBits) state).length +
        2*c*(input.2.length+1)^d := by
  cases state with
  | none => simp [decoderManyStep]
  | some s =>
    unfold decoderManyStep
    simp only [Option.elim_some]
    split
    · omega
    · have h := hsize (s.2.take input.2.length)
      have hlen : (s.2.take input.2.length).length+1 ≤ input.2.length+1 := by
        simp only [List.length_take]; omega
      have hp : c*((s.2.take input.2.length).length+1)^d ≤ c*(input.2.length+1)^d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlen d)
      cases hd : da (s.2.take input.2.length) with
      | none => simp
      | some p =>
        rw [hd] at h
        simp only [Option.elim_some,encOption_some,List.length_cons,length_encPair,
          encList_cons,List.length_append,length_frame,encBits_apply] at h ⊢
        simp only [Nat.mul_assoc] at *
        omega

lemma native_decoderManyLoop {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderManyLoop da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  obtain ⟨c,d,hsize⟩ := ha.polyBounded_length.exists_le
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hcount := length_bits.comp (snd encNat encBits)
  have hinit := (optionSome encS).comp ((const ([] : List α)).prod (snd encNat encBits))
  apply iterateWithInput_of_bounded_growth hcount hinit (native_decoderManyStep encA da ha)
  refine ⟨PolyBounded.of_forall_le (2*c) d ?_,decoderManyStep_growth encA da c d ?_⟩
  · intro input
    have hlen := length_le_encPair_right encNat encBits input
    simp only [encBits_apply] at hlen
    exact Nat.mul_le_mul_left (2*c) (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d)
  · simpa only [encBits_apply] using hsize

end APSCounting893.Main
end Component_47

section Component_48
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderMany {α : Type} (encA : α ↪ Word)
    (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderMany da) (encPair encNat encBits)
      (encOption (encPair (encList encA) encBits)) := by
  let encI := encPair encNat encBits
  let encS := encPair (encList encA) encBits
  have hi := fst encI encS
  have hs := snd encI encS
  have hguard := decide_eq' (unary_to_binary.comp ((length_list encA).comp hs.fst')) hi.fst'
  have hreverse := (listReverse encA).comp hs.fst'
  have hsome := (optionSome encS).comp (hreverse.prod hs.snd')
  have hbody := hguard.ite_decide hsome (const (none : ManyState α))
  exact optionElimWithInput
    (body := fun (p : ℕ × Word) (s : List α × Word) =>
      if s.1.length = p.1 then some (s.1.reverse,s.2) else none)
    (native_decoderManyLoop encA da ha) (const (none : ManyState α)) hbody

lemma native_decoderMap {α β : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (f : α → β) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits)))
    (hf : ComputableTidilyInPolyTime f encA encB) :
    ComputableTidilyInPolyTime (decoderMap f da) encBits (encOption (encPair encB encBits)) := by
  have hp := snd encBits (encPair encA encBits)
  have hbody := (optionSome (encPair encB encBits)).comp ((hf.comp hp.fst').prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (_ : Word) (p : α × Word) => some (f p.1,p.2))
    ha (const (none : Option (β × Word))) hbody
  apply hh.of_enc_eq
  intro w
  unfold decoderMap
  cases da w <;> rfl

end APSCounting893.Main
end Component_48

section Component_49
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decoderWith {α β γ : Type} (encA : α ↪ Word) (encB : β ↪ Word)
    (encC : γ ↪ Word) (da : Word → Option (β × Word)) (f : α → β → γ)
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encB encBits)))
    (hf : ComputableTidilyInPolyTime (fun p : α × β => f p.1 p.2) (encPair encA encB) encC) :
    ComputableTidilyInPolyTime (decoderWith da f) (encPair encA encBits)
      (encOption (encPair encC encBits)) := by
  have hparse := ha.comp (snd encA encBits)
  have hs := fst (encPair encA encBits) (encPair encB encBits)
  have hp := snd (encPair encA encBits) (encPair encB encBits)
  have hv := hf.comp (hs.fst'.prod hp.fst')
  have hsome := (optionSome (encPair encC encBits)).comp (hv.prod hp.snd')
  have hh := optionElimWithInput
    (body := fun (saved : α × Word) (q : β × Word) => some (f saved.1 q.1,q.2))
    hparse (const (none : Option (γ × Word))) hsome
  apply hh.of_enc_eq
  intro p
  unfold decoderWith
  dsimp only [Function.comp_apply]
  cases da p.2 <;> rfl

lemma native_decoderList {α : Type} (encA : α ↪ Word) (da : Word → Option (α × Word))
    (ha : ComputableTidilyInPolyTime da encBits (encOption (encPair encA encBits))) :
    ComputableTidilyInPolyTime (decoderList da) encBits
      (encOption (encPair (encList encA) encBits)) :=
  native_decoderBind encNat (encList encA) decodeNat _ native_decodeNat (native_decoderMany encA da ha)

end APSCounting893.Main
end Component_49

section Component_50
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM

end APSCounting893.Main
end Component_50

section Component_51
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_rawVariable : ComputableTidilyInPolyTime rawVariable encNat encRawGate := by
  exact (const 0).prod ((id' (encIn:=encNat)).prod ((const 0).prod (const false)))

lemma native_rawConstant : ComputableTidilyInPolyTime rawConstant
    (encPair (encPair encBool encNat) encNat) encRawGate := by
  have hi := id' (encIn:=encPair (encPair encBool encNat) encNat)
  exact (const 1).prod (hi.fst'.snd'.prod (hi.snd'.prod hi.fst'.fst'))

lemma native_rawOperation : ComputableTidilyInPolyTime
    (fun p : ℕ × (ℕ × ℕ) => rawOperation p.1 p.2)
    (encPair encNat (encPair encNat encNat)) encRawGate := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact hi.fst'.prod (hi.snd'.fst'.prod (hi.snd'.snd'.prod (const false)))

lemma native_decodeRawConstantBody : ComputableTidilyInPolyTime decodeRawConstantBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hz := (optionSome (encPair encRawGate encBits)).comp
    ((const (rawConstant ((false,0),1))).prod hw)
  have hr := (native_decoderMap _ _ rawConstant decodeRawRational
    native_decodeRawRational native_rawConstant).comp hw
  exact hzero.ite_decide hz (hone.ite_decide hr (const none))

lemma native_decodeRawConstant : ComputableTidilyInPolyTime decodeRawConstant encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawConstantBody

lemma native_decodeRawGateBody : ComputableTidilyInPolyTime decodeRawGateBody
    (encPair encNat encBits) (encOption (encPair encRawGate encBits)) := by
  have hn := fst encNat encBits
  have hw := snd encNat encBits
  have hzero := decide_eq' hn (const 0)
  have hone := decide_eq' hn (const 1)
  have hsmall := binary_le' hn (const 5)
  have hv := (native_decoderMap encNat encRawGate rawVariable decodeNat
    native_decodeNat native_rawVariable).comp hw
  have hc := native_decodeRawConstant.comp hw
  have hop := native_decoderWith encNat (encPair encNat encNat) encRawGate
    (decoderPair decodeNat decodeNat) rawOperation
    (native_decoderPair encNat encNat decodeNat decodeNat native_decodeNat native_decodeNat)
    native_rawOperation
  exact hzero.ite_decide hv (hone.ite_decide hc (hsmall.ite_decide hop (const none)))

lemma native_decodeRawGate : ComputableTidilyInPolyTime decodeRawGate encBits
    (encOption (encPair encRawGate encBits)) :=
  native_decoderBind encNat encRawGate decodeNat _ native_decodeNat native_decodeRawGateBody

lemma native_decodeRawCircuit : ComputableTidilyInPolyTime decodeRawCircuit encBits
    (encOption (encPair encRawCircuit encBits)) :=
  native_decoderPair encNat (encPair (encList encRawGate) (encList encNat)) decodeNat _
    native_decodeNat
    (native_decoderPair (encList encRawGate) (encList encNat) _ _
      (native_decoderList encRawGate decodeRawGate native_decodeRawGate)
      (native_decoderList encNat decodeNat native_decodeNat))

end APSCounting893.Main
end Component_51

section Component_52
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

lemma native_encodeList {α : Type} (encA : α ↪ Word) (f : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) :
    ComputableTidilyInPolyTime (encodeList f) (encList encA) encBits := by
  have hcount := native_encodeNat.comp (unary_to_binary.comp (length_list encA))
  have hwords := map hf
  have hflat := bitsFlatten hwords
  have hh := bitsAppend hcount hflat
  apply hh.of_enc_eq
  intro xs
  simp only [encodeList,Function.comp_def,List.flatMap_def]

end APSCounting893.Main
end Component_52

section Component_53
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace APSCounting893.Main

lemma decoderManyStep_idle {α : Type} (da : Word → Option (α × Word)) (input : ℕ × Word)
    (acc : List α) (rest : Word) (h : acc.length = input.1) :
    decoderManyStep da input (some (acc,rest)) = some (acc,rest) := by
  simp [decoderManyStep,h]

lemma decoderManyStep_steps {α : Type} (da : Word → Option (α × Word))
    (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length)
    (xs acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]

lemma decoderMany_code {α : Type} (da : Word → Option (α × Word)) (encode : α → Word)
    (hparse : ∀ a rest, da (encode a ++ rest) = some (a,rest))
    (hpos : ∀ a, 0 < (encode a).length) (xs : List α) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs,rest) := by
  let w := xs.flatMap encode ++ rest
  have hxlen : xs.length ≤ w.length := by
    have hh : ∀ ys : List α, ys.length ≤ (ys.flatMap encode).length := by
      intro ys
      induction ys with
      | nil => simp
      | cons a ys ih =>
        have := hpos a
        simp only [List.length_cons,List.flatMap_cons,List.length_append]
        omega
    have := hh xs
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_steps da encode hparse hpos xs [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) xs.reverse rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop]

end APSCounting893.Main
end Component_53

section Component_54
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace APSCounting893.Main

lemma decoderManyStep_mapped_steps {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α)
    (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (acc : List α) (rest : Word) (limit : Word)
    (hlen : (xs.flatMap encode ++ rest).length ≤ limit.length) :
    (decoderManyStep da (acc.length+xs.length,limit))^[xs.length]
      (some (acc,xs.flatMap encode ++ rest)) = some (xs.reverse.map value ++ acc,rest) := by
  induction xs generalizing acc with
  | nil => simp
  | cons a xs ih =>
    rw [List.length_cons,Function.iterate_succ_apply]
    have hne : acc.length ≠ acc.length+(a::xs).length := by simp
    have htake : ((a::xs).flatMap encode ++ rest).take limit.length =
        (a::xs).flatMap encode ++ rest := List.take_of_length_le hlen
    have hstep : decoderManyStep da (acc.length+(a::xs).length,limit)
        (some (acc,(a::xs).flatMap encode ++ rest)) =
        some (value a::acc,xs.flatMap encode ++ rest) := by
      simp only [decoderManyStep,Option.elim_some,if_neg hne]
      rw [htake]
      simp [List.flatMap_cons,List.append_assoc,hparse a (by simp)]
    have hstep' := hstep
    simp only [List.length_cons] at hstep'
    rw [hstep']
    have hlen' : (xs.flatMap encode ++ rest).length ≤ limit.length := by
      simp only [List.flatMap_cons,List.length_append] at hlen ⊢
      omega
    have heq : acc.length+(xs.length+1)=(value a::acc).length+xs.length := by simp; omega
    simp only [heq]
    rw [ih (fun b hb => hparse b (by simp [hb])) (fun b hb => hpos b (by simp [hb])) (value a::acc) hlen']
    simp [List.reverse_cons,List.append_assoc]


lemma decoderMany_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderMany da (xs.length,xs.flatMap encode ++ rest) = some (xs.map value,rest) := by
  let w := xs.flatMap encode ++ rest
  have hh : ∀ (ys : List β), (∀ a ∈ ys, 0 < (encode a).length) →
      ys.length ≤ (ys.flatMap encode).length := by
    intro ys hy
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have ha := hy a (by simp)
      have hi := ih (fun b hb => hy b (by simp [hb]))
      simp only [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have hxlen : xs.length ≤ w.length := by
    have := hh xs hpos
    simp only [w,List.length_append]
    omega
  have hsteps := decoderManyStep_mapped_steps da encode value xs hparse hpos [] rest w le_rfl
  simp only [List.length_nil,Nat.zero_add,List.append_nil] at hsteps
  have hidle := decoderManyStep_idle da (xs.length,w) (xs.reverse.map value) rest (by simp)
  have hloop : decoderManyLoop da (xs.length,w)=some (xs.reverse.map value,rest) := by
    unfold decoderManyLoop
    rw [show w.length=(w.length-xs.length)+xs.length by omega,Function.iterate_add_apply,hsteps]
    exact Function.iterate_fixed hidle _
  simp [decoderMany,w,hloop,List.map_reverse]

lemma decoderList_mapped_code {α β : Type} (da : Word → Option (α × Word))
    (encode : β → Word) (value : β → α) (xs : List β)
    (hparse : ∀ a ∈ xs, ∀ rest, da (encode a ++ rest) = some (value a,rest))
    (hpos : ∀ a ∈ xs, 0 < (encode a).length) (rest : Word) :
    decoderList da (encodeList encode xs ++ rest) = some (xs.map value,rest) := by
  simp only [decoderList,decoderBind,encodeList,List.append_assoc,decodeNat_code,Option.elim_some]
  exact decoderMany_mapped_code da encode value xs hparse hpos rest

end APSCounting893.Main
end Component_54

section Component_55
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientQueryPrefix (w : Word) : ℕ × Word:=(decodeNat w).getD (0,[])
def coefficientQueryHead (w : Word) : Word:=
  (coefficientQueryPrefix w).2.take (min (coefficientQueryPrefix w).1 w.length)
def coefficientQueryTail (w : Word) : Word:=
  (coefficientQueryPrefix w).2.drop (min (coefficientQueryPrefix w).1 w.length)
lemma native_coefficient_query_prefix :
    ComputableTidilyInPolyTime coefficientQueryPrefix encBits (encPair encNat encBits):=
  optionGetDWithInput native_decodeNat (const (0,[]))
lemma native_coefficient_query_head_tail :
    ComputableTidilyInPolyTime coefficientQueryHead encBits encBits ∧
    ComputableTidilyInPolyTime coefficientQueryTail encBits encBits := by
  have hP:=native_coefficient_query_prefix
  have hLen:=unary_to_binary.comp length_bits
  have hClampRaw:=ite_decide (binary_le' hP.fst' hLen) hP.fst' hLen
  have hClamp : ComputableTidilyInPolyTime
      (fun w : Word=>min (coefficientQueryPrefix w).1 w.length) encBits encNat:=by
    apply hClampRaw.of_enc_eq
    intro w
    by_cases h : (coefficientQueryPrefix w).1 ≤ w.length
    · simp only [Function.comp_apply,h,ite_true,min_eq_left h]
    · simp only [Function.comp_apply,h,ite_false,min_eq_right (by omega : w.length ≤ (coefficientQueryPrefix w).1)]
  have hUnary:=binary_to_unary_bounded hClamp length_bits (fun w=>Nat.min_le_right _ _)
  exact ⟨bitsTakeWithInput hP.snd' hUnary,bitsDropWithInput hP.snd' hUnary⟩
lemma coefficient_query_head_tail_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryHead (coefficientQuery x e p q)=x ∧
    coefficientQueryTail (coefficientQuery x e p q)=
      encodeList encodeNat (List.ofFn (fun i=>e i))++p.encode++encodeNat q := by
  have hPrefix : coefficientQueryPrefix (coefficientQuery x e p q)=
      (x.length,x++encodeList encodeNat (List.ofFn (fun i=>e i))++p.encode++encodeNat q):=by
    simp only [coefficientQueryPrefix,coefficientQuery,List.append_assoc,decodeNat_code,Option.getD_some]
  have hLength : x.length ≤ (coefficientQuery x e p q).length:=by
    simp only [coefficientQuery,List.length_append]
    omega
  simp only [coefficientQueryHead,coefficientQueryTail,hPrefix,min_eq_left hLength,List.append_assoc,
    List.take_left,List.drop_left,true_and]
def coefficientQueryExponentData (w : Word) : List ℕ × Word:=
  (decoderList decodeNat (coefficientQueryTail w)).getD ([],[])
lemma native_coefficient_query_exponent_data :
    ComputableTidilyInPolyTime coefficientQueryExponentData encBits (encPair (encList encNat) encBits):=
  optionGetDWithInput
    ((native_decoderList encNat decodeNat native_decodeNat).comp native_coefficient_query_head_tail.2)
    (const ([],[]))
lemma coefficient_query_exponent_data_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryExponentData (coefficientQuery x e p q)=
      (List.ofFn (fun i=>e i),p.encode++encodeNat q) := by
  have hParsed:=decoderList_mapped_code decodeNat encodeNat id (List.ofFn (fun i=>e i))
    (fun a _ rest=>decodeNat_code a rest) (fun a _=>by simp [encodeNat]) (p.encode++encodeNat q)
  unfold coefficientQueryExponentData
  rw [(coefficient_query_head_tail_code x e p q).2]
  simpa only [List.append_assoc,List.map_id,Option.getD_some] using congrArg
    (fun o : Option (List ℕ × Word)=>o.getD ([],[])) hParsed
end APSCounting893.Main
end Component_55

section Component_56
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientQueryPartTag (w : Word) : ℕ:=
  let t:=(coefficientQueryExponentData w).2
  if t.headD false then 2 else if t.tail.headD false then 1 else 0
def coefficientQueryBitTail (w : Word) : Word:=
  let t:=(coefficientQueryExponentData w).2
  if t.headD false then t.tail else t.tail.tail
def coefficientQueryBitPosition (w : Word) : ℕ:=
  ((decodeNat (coefficientQueryBitTail w)).getD (0,[])).1
def coefficientQueryPartWord (tag : ℕ) : Word:=
  if tag=0 then [false,false] else if tag=1 then [false,true] else [true]
lemma native_coefficient_query_part_word :
    ComputableTidilyInPolyTime coefficientQueryPartWord encNat encBits:=
  ite_decide (decide_eq' (id' (encIn:=encNat)) (const 0)) (const [false,false])
    (ite_decide (decide_eq' (id' (encIn:=encNat)) (const 1)) (const [false,true]) (const [true]))
lemma native_coefficient_query_part_tag :
    ComputableTidilyInPolyTime coefficientQueryPartTag encBits encNat := by
  have ht:=native_coefficient_query_exponent_data.snd'
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.comp ht).cond (const 2) ((hHead.comp (bitsTail.comp ht)).cond (const 1) (const 0))
lemma native_coefficient_query_bit_tail :
    ComputableTidilyInPolyTime coefficientQueryBitTail encBits encBits := by
  have ht:=native_coefficient_query_exponent_data.snd'
  exact ((headD (encA:=encBool) (encL:=encBits) false).comp ht).cond
    (bitsTail.comp ht) (bitsTail.comp (bitsTail.comp ht))
lemma native_coefficient_query_bit_position :
    ComputableTidilyInPolyTime coefficientQueryBitPosition encBits encNat:=
  (optionGetDWithInput (native_decodeNat.comp native_coefficient_query_bit_tail) (const (0,[]))).fst'
lemma coefficient_query_parts_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryPartTag (coefficientQuery x e p q)=
      (match p with | .sign=>0 | .numerator=>1 | .denominator=>2) ∧
    coefficientQueryBitPosition (coefficientQuery x e p q)=q ∧
    coefficientQueryPartWord (coefficientQueryPartTag (coefficientQuery x e p q))=p.encode := by
  have hd : decodeNat (encodeNat q)=some (q,[]):=by simpa using decodeNat_code q []
  cases p <;> simp [coefficientQueryPartTag,coefficientQueryBitPosition,coefficientQueryBitTail,
    coefficient_query_exponent_data_code,CoefficientPart.encode,coefficientQueryPartWord,hd]
lemma coefficient_query_part_tag_le (w : Word) : coefficientQueryPartTag w ≤ 2:=by
  unfold coefficientQueryPartTag
  dsimp only
  split_ifs <;> omega

def coefficientQueryCanonicalCode (w : Word) : Word:=
  encodeNat (coefficientQueryHead w).length++coefficientQueryHead w++
    encodeList encodeNat (coefficientQueryExponentData w).1++
    coefficientQueryPartWord (coefficientQueryPartTag w)++encodeNat (coefficientQueryBitPosition w)
def coefficientQueryCanonicalValid (w : Word) : Bool:=
  decide ((coefficientQueryExponentData w).1.length=4) && decide (w=coefficientQueryCanonicalCode w)
lemma native_coefficient_query_canonical_code :
    ComputableTidilyInPolyTime coefficientQueryCanonicalCode encBits encBits := by
  have hh:=native_coefficient_query_head_tail.1
  have hHeadLength:=unary_to_binary.comp (length_bits.comp hh)
  have hFirst:=bitsAppend (native_encodeNat.comp hHeadLength) hh
  have hExponents:=(native_encodeList encNat encodeNat native_encodeNat).comp native_coefficient_query_exponent_data.fst'
  exact bitsAppend (bitsAppend (bitsAppend hFirst hExponents)
    (native_coefficient_query_part_word.comp native_coefficient_query_part_tag))
    (native_encodeNat.comp native_coefficient_query_bit_position)
lemma native_coefficient_query_canonical_valid :
    ComputableTidilyInPolyTime coefficientQueryCanonicalValid encBits encBool:=
  bool_and' (decide_eq' (unary_to_binary.comp ((length_list encNat).comp native_coefficient_query_exponent_data.fst'))
    (const 4)) (decide_eq' (id' (encIn:=encBits)) native_coefficient_query_canonical_code)
lemma coefficient_query_canonical_valid_code (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ) :
    coefficientQueryCanonicalValid (coefficientQuery x e p q)=true := by
  obtain ⟨hTag,hPosition,hPart⟩:=coefficient_query_parts_code x e p q
  simp only [coefficientQueryCanonicalValid,coefficient_query_exponent_data_code,List.length_ofFn,
    decide_true,Bool.true_and,decide_eq_true_eq,coefficientQueryCanonicalCode,
    (coefficient_query_head_tail_code x e p q).1,hPart,hPosition]
  rfl
end APSCounting893.Main
end Component_56

section Component_57
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_pairWord {α : Type} {encA : α ↪ Word} (f g : α → Word)
    (hf : ComputableTidilyInPolyTime f encA encBits) (hg : ComputableTidilyInPolyTime g encA encBits) :
    ComputableTidilyInPolyTime (fun x => pairWord (f x) (g x)) encA encBits :=
  (bitsAppend ((bitsFrame encBits).comp hf) hg).of_enc_eq (fun _ => rfl)

lemma native_extendedQueryDataWord {α : Type} {encA : α ↪ Word} (w : α → Word) (B Q P : α → ℕ)
    (hw : ComputableTidilyInPolyTime w encA encBits)
    (hB : ComputableTidilyInPolyTime B encA encNat) (hQ : ComputableTidilyInPolyTime Q encA encNat)
    (hP : ComputableTidilyInPolyTime P encA encNat) :
    ComputableTidilyInPolyTime (fun x => extendedQueryDataWord (w x) (B x) (Q x) (P x)) encA encBits := by
  exact (native_pairWord _ _ hw (native_pairWord _ _ (natBits.comp hB)
    (native_pairWord _ _ (natBits.comp hQ) (natBits.comp hP)))).of_enc_eq (fun _ => rfl)

end APSCounting893.Main
end Component_57

section Component_58
set_option autoImplicit false
namespace APSCounting893.Main
lemma unframe_pairWord (x y : Word) : Turing.MultiTapeTM.unframe (pairWord x y)=x :=
  Turing.MultiTapeTM.unframe_frame_append x y
lemma dropFrame_pairWord (x y : Word) : Turing.MultiTapeTM.dropFrame (pairWord x y)=y :=
  Turing.MultiTapeTM.dropFrame_frame_append x y
end APSCounting893.Main
end Component_58

section Component_59
set_option autoImplicit false
namespace APSCounting893.Main

lemma bounded_natural_digits_block (B : ℕ) (hB : 0<B) (a : List ℕ)
    (ha : ∀ x ∈ a,x<B) (q : ℕ) :
    Nat.ofDigits B a/B^q%B=a.getD q 0 := by
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop q hB a ha,Nat.ofDigits_mod_eq_head!]
  have hHead : (a.drop q).head! = a.getD q 0 := by
    simp only [List.head!_eq_head?_getD,List.head?_drop,List.getD]
    rfl
  rw [hHead]
  apply Nat.mod_eq_of_lt
  by_cases hq : q<a.length
  · rw [List.getD_eq_getElem _ _ hq]
    exact ha _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact hB
end APSCounting893.Main
end Component_59

section Component_60
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def finiteResultantQueryIndex (B : Word → ℕ) (w : Word) : ℕ :=
  let b := B (unframe (coefficientQueryHead w))
  let es := (coefficientQueryExponentData w).1
  es.getD 0 0+es.getD 1 0*b+es.getD 2 0*(b*b)+es.getD 3 0*(b*b*b)
def finiteResultantCoefficientQuery (B : Word → ℕ) (w : Word) : Word :=
  let h := coefficientQueryHead w
  pairWord (frame (unframe h)++(finiteResultantQueryIndex B w).bits) (dropFrame h)
lemma native_finite_resultant_query_index (B : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ComputableTidilyInPolyTime (finiteResultantQueryIndex B) encBits encNat := by
  have hExp : ComputableTidilyInPolyTime (fun w : Word => (coefficientQueryExponentData w).1) encBits (encList encNat) :=
    native_coefficient_query_exponent_data.fst'
  have h0 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 0)
  have h1 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 1)
  have h2 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 2)
  have h3 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 3)
  have hb := hB.comp (ComputableTidilyInPolyTime.unframe.comp native_coefficient_query_head_tail.1)
  exact binary_add' (binary_add' (binary_add' h0 (binary_mul' h1 hb))
    (binary_mul' h2 (binary_mul' hb hb))) (binary_mul' h3 (binary_mul' (binary_mul' hb hb) hb))
lemma native_finite_resultant_coefficient_query (B : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ComputableTidilyInPolyTime (finiteResultantCoefficientQuery B) encBits encBits := by
  have hh := native_coefficient_query_head_tail.1
  exact native_pairWord _ _
    (bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hh))
      (natBits.comp (native_finite_resultant_query_index B hB)))
    (ComputableTidilyInPolyTime.dropFrame.comp hh)
lemma finite_resultant_coefficient_query_code (B : Word → ℕ) (x field : Word)
    (e : Fin 4 →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    finiteResultantCoefficientQuery B (coefficientQuery (pairWord x field) e part q)=
      pairWord (frame x++(e 0+e 1*B x+e 2*(B x*B x)+e 3*(B x*B x*B x)).bits) field := by
  unfold finiteResultantCoefficientQuery finiteResultantQueryIndex
  simp only [(coefficient_query_head_tail_code (pairWord x field) e part q).1,
    coefficient_query_exponent_data_code,unframe_pairWord,dropFrame_pairWord]
  have hGet (i : ℕ) (hi : i<4) : (List.ofFn (fun j : Fin 4 => e j)).getD i 0=e ⟨i,hi⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi),List.getElem_ofFn]
  rw [hGet 0 (by decide),hGet 1 (by decide),hGet 2 (by decide),hGet 3 (by decide)]
  rfl
lemma finite_resultant_query_digits (B : ℕ) (hB : 0<B) (e : Fin 4 →₀ ℕ)
    (he : ∀ i,e i<B) :
    Finsupp.equivFunOnFinite.symm (fun i : Fin 4 =>
      (e 0+e 1*B+e 2*(B*B)+e 3*(B*B*B))/B^i.val%B)=e := by
  classical
  have hSmall : ∀ a∈List.ofFn (fun i : Fin 4 => e i),a<B := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact he i
  have hEncode : Nat.ofDigits B (List.ofFn (fun i : Fin 4 => e i))=
      e 0+e 1*B+e 2*(B*B)+e 3*(B*B*B) := by
    simp only [List.ofFn_succ,List.ofFn_zero,Nat.ofDigits_cons,Nat.ofDigits_nil]
    change e 0+B*(e 1+B*(e 2+B*(e 3+B*0)))=_
    ring
  ext i
  have h := bounded_natural_digits_block B hB (List.ofFn (fun i : Fin 4 => e i)) hSmall i.val
  rw [hEncode] at h
  simpa only [Finsupp.coe_equivFunOnFinite_symm,List.getD_eq_getElem _ _
    (by simp : i.val<(List.ofFn (fun j : Fin 4 => e j)).length),List.getElem_ofFn] using h
end APSCounting893.Main
end Component_60

section Component_61
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma four_coordinate_list_reconstruct (ds : List ℕ) (hLength : ds.length=4) :
    List.ofFn (fun i : Fin 4=>ds.getD i.val 0)=ds := by
  apply List.ext_getElem
  · simp only [List.length_ofFn,hLength]
  · intro i hi hj
    simpa only [List.getElem_ofFn] using List.getD_eq_getElem ds 0 hj
noncomputable def coefficientQueryParsedExponent (w : Word) : Fin 4 →₀ ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>(coefficientQueryExponentData w).1.getD i.val 0)
def coefficientQueryParsedPart (w : Word) : CoefficientPart:=
  if coefficientQueryPartTag w=0 then .sign else
    if coefficientQueryPartTag w=1 then .numerator else .denominator
lemma coefficient_query_parsed_part_word (w : Word) :
    coefficientQueryPartWord (coefficientQueryPartTag w)=(coefficientQueryParsedPart w).encode := by
  unfold coefficientQueryPartWord coefficientQueryParsedPart
  split_ifs <;> rfl
lemma coefficient_query_canonical_valid_iff (w : Word) :
    coefficientQueryCanonicalValid w=true ↔
      ∃ (x : Word) (e : Fin 4 →₀ ℕ) (p : CoefficientPart) (q : ℕ),w=coefficientQuery x e p q := by
  constructor
  · intro hValid
    have hh : (coefficientQueryExponentData w).1.length=4 ∧ w=coefficientQueryCanonicalCode w:=by
      simpa only [coefficientQueryCanonicalValid,Bool.and_eq_true,decide_eq_true_eq] using hValid
    refine ⟨coefficientQueryHead w,coefficientQueryParsedExponent w,
      coefficientQueryParsedPart w,coefficientQueryBitPosition w,?_⟩
    conv_lhs => rw [hh.2]
    unfold coefficientQueryCanonicalCode coefficientQuery
    have hList : List.ofFn (fun i=>coefficientQueryParsedExponent w i)=(coefficientQueryExponentData w).1:=by
      exact four_coordinate_list_reconstruct _ hh.1
    rw [hList,coefficient_query_parsed_part_word]
  · rintro ⟨x,e,p,q,rfl⟩
    exact coefficient_query_canonical_valid_code x e p q
end APSCounting893.Main
end Component_61

section Component_62

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def haltMachine (b : Bool) : OracleMachine where
  states := 1
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun _ _ => .halt b

lemma haltMachine_answer_one (b : Bool) (A : Language) (x w : Word) :
    (machineRun (haltMachine b) A x w 1).answer = some b := rfl

lemma constant_inOracleP (A : Language) (b : Bool) : InOracleP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, ?_⟩
  intro x
  exact ⟨b, haltMachine_answer_one b A x [], Iff.rfl⟩

lemma constant_inOraclePP (A : Language) (b : Bool) : InOraclePP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, 0, 0, ?_, ?_⟩
  · intro x w hw
    rw [show polyBound 1 0 x.length = 1 by simp [polyBound], haltMachine_answer_one]
    rfl
  · intro x
    simp only [polyBound, pow_zero, mul_one, zero_mul, pow_zero, haltMachine_answer_one]
    cases b <;> simp

lemma constant_inCountingHierarchy (b : Bool) : InCountingHierarchy (fun _ => b = true) := by
  exact ⟨0, constant_inOracleP (fun _ => False) b⟩

lemma constant_atCHLevel (j : ℕ) (b : Bool) : AtCHLevel j (fun _ => b = true) := by
  induction j with
  | zero => exact constant_inOracleP _ b
  | succ j ih => exact ⟨fun _ => b = true, ih, constant_inOraclePP _ b⟩

lemma machineStep_halted (M : OracleMachine) (A : Language) (cfg : MachineConfig M)
    (h : cfg.answer.isSome) : machineStep M A cfg = cfg := by
  simp only [machineStep, if_pos h]

lemma machineRun_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun M A x w (t + 1) = machineStep M A (machineRun M A x w t) := by
  exact Function.iterate_succ_apply' _ _ _

lemma machineRun_halted_persistent (M : OracleMachine) (A : Language) (x w : Word)
    (t s : ℕ) (h : (machineRun M A x w t).answer.isSome) :
    machineRun M A x w (t + s) = machineRun M A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ]
      rw [machineRun_succ]
      rw [ih, machineStep_halted M A _ h]

end APSCounting893.Main
end Component_62

section Component_63

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def negateMachine (M : OracleMachine) : OracleMachine :=
  { M with transition := fun q symbols => match M.transition q symbols with
    | .step q write move => .step q write move
    | .query yes no => .query yes no
    | .halt b => .halt (!b) }

def negateConfig (M : OracleMachine) (cfg : MachineConfig M) : MachineConfig (negateMachine M) where
  state := cfg.state
  tapes := cfg.tapes
  answer := cfg.answer.map Bool.not

lemma negateMachine_step (M : OracleMachine) (A : Language) (cfg : MachineConfig M) :
    machineStep (negateMachine M) A (negateConfig M cfg) = negateConfig M (machineStep M A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : M.transition q (fun j => (tapes j).read (tapes j).head) with
      | step q' write move => simp [machineStep, negateMachine, negateConfig, h]
      | query yes no => simp [machineStep, negateMachine, negateConfig, h]
      | halt b => simp [machineStep, negateMachine, negateConfig, h]

lemma negateMachine_initial (M : OracleMachine) (x w : Word) :
    initialConfig (negateMachine M) x w = negateConfig M (initialConfig M x w) := rfl

lemma negateMachine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun (negateMachine M) A x w t = negateConfig M (machineRun M A x w t) := by
  induction t with
  | zero => exact negateMachine_initial M x w
  | succ t ih =>
      rw [machineRun_succ, machineRun_succ, ih, negateMachine_step]

lemma InOracleP.compl {A L : Language} (hL : InOracleP A L) : InOracleP A (fun x => ¬ L x) := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨negateMachine M, c, d, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hM x
  refine ⟨!b, ?_, ?_⟩
  · rw [negateMachine_run]
    change (machineRun M A x [] (polyBound c d x.length)).answer.map Bool.not = some (!b)
    rw [hb]
    rfl
  · cases b <;> simp_all

lemma InOracleP.inOraclePP {A L : Language} (hL : InOracleP A L) : InOraclePP A L := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨M, c, d, 0, 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa [polyBound] using hw)
    subst w
    obtain ⟨b, hb, _⟩ := hM x
    rw [hb]
    rfl
  · intro x
    obtain ⟨b, hb, hbx⟩ := hM x
    have hset : {w : Word | w.length = polyBound 0 0 x.length ∧
        (machineRun M A x w (polyBound c d x.length)).answer = some true} =
        if b then {[]} else ∅ := by
      ext w
      simp only [polyBound, zero_mul, List.length_eq_zero_iff, Set.mem_setOf_eq]
      by_cases hw : w = []
      · subst w
        dsimp [polyBound] at hb
        cases b <;> simp [hb]
      · simp [hw]
    rw [hset]
    cases b <;> simp_all [polyBound]

end APSCounting893.Main
end Component_63

section Component_64
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def taggedOracle (A : Language) : Language
  | false::false::rest => A rest
  | false::true::rest => ¬ A rest
  | true::b::_ => b=true
  | _ => False

def taggedOracleProgram : StackProgram (Fin 7) 0 where
  initial:=0
  transition:=fun q =>
    if q=0 then .pop 0 1 2 6
    else if q=1 then .pop 0 3 4 6
    else if q=2 then .pop 0 6 5 6
    else if q=3 then .query 0 5 6
    else if q=4 then .query 0 6 5
    else .halt (decide (q=5))

lemma taggedOracleProgram_answer (A : Language) (x : Word) :
    (taggedOracleProgram.run A x [] 4).answer=
      some (@decide (taggedOracle A x) (Classical.propDecidable _)) := by
  classical
  cases x with
  | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
      StackProgram.initialConfig,Function.iterate_succ_apply']
  | cons b rest =>
    cases b with
    | false =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons mode rest =>
        cases mode <;> by_cases ha : A rest <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply',ha]
    | true =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons b rest => cases b <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply']

lemma taggedOracle_inOracleP (A : Language) : InOracleP A (taggedOracle A) := by
  apply stack_program_polynomial_simulation taggedOracleProgram A (taggedOracle A) 4 0
  intro x
  refine ⟨@decide (taggedOracle A x) (Classical.propDecidable _),?_,by simp⟩
  simpa only [polyBound,pow_zero,mul_one] using taggedOracleProgram_answer A x

lemma AtCHLevel.tagged {j : ℕ} {A : Language} (hA : AtCHLevel j A) :
    AtCHLevel (j+1) (taggedOracle A) := ⟨A,hA,(taggedOracle_inOracleP A).inOraclePP⟩

end APSCounting893.Main
end Component_64

section Component_65
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_preimage {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+2) (fun x => taggedOracle A (f x)) := by
  exact ⟨taggedOracle A,hA.tagged,(native_polynomial_oracle_preimage f hf (taggedOracle A)).inOraclePP⟩

lemma AtCHLevel.native_tagged_majority {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) :
    AtCHLevel (j+3) (fun x => 2^polyBound a b x.length <
      2*Set.ncard {w : Word | w.length=polyBound a b x.length ∧ taggedOracle A (f (pairWord x w))}) := by
  exact ⟨fun z => taggedOracle A (f z),hA.native_tagged_preimage f hf,
    bounded_majority_oracle_pp _ a b⟩

end APSCounting893.Main
end Component_65

section Component_66
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma InCountingHierarchy.native_preimage_general {A : Language} (hA : InCountingHierarchy A)
    (f : Word → Word) (hf : ComputableTidilyInPolyTime f encBits encBits) :
    InCountingHierarchy (fun x => A (f x)) := by
  obtain ⟨j,hj⟩ := hA
  have h := hj.native_tagged_preimage (fun x => [false,false]++f x)
    (bitsAppend (const [false,false]) hf).computableInPolyTime
  have he : (fun x => taggedOracle A ([false,false]++f x)) = (fun x => A (f x)) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

lemma InCountingHierarchy.complement_general {A : Language} (hA : InCountingHierarchy A) :
    InCountingHierarchy (fun x => ¬ A x) := by
  obtain ⟨j,hj⟩ := hA
  have h := hj.native_tagged_preimage (fun x : Word => [false,true]++x)
    (bitsAppend (const [false,true]) (id' (encIn:=encBits))).computableInPolyTime
  have he : (fun x => taggedOracle A ([false,true]++x)) = (fun x => ¬ A x) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

lemma InCountingHierarchy.union_general {A B : Language}
    (hA : InCountingHierarchy A) (hB : InCountingHierarchy B) :
    InCountingHierarchy (fun x => A x ∨ B x) := by
  have h := (counting_hierarchy_intersection _ _
    hA.complement_general hB.complement_general).complement_general
  have he : (fun x => ¬ (¬ A x ∧ ¬ B x)) = (fun x => A x ∨ B x) := by
    funext x
    apply propext
    tauto
  rw [he] at h
  exact h

lemma native_bool_language_in_ch (f : Word → Bool)
    (hf : ComputableTidilyInPolyTime f encBits encBool) :
    InCountingHierarchy (fun x => f x = true) := by
  have hFalse : AtCHLevel 0 (fun _ : Word => False) := by
    simpa only [Bool.false_eq_true] using constant_atCHLevel 0 false
  have h := hFalse.native_tagged_preimage (fun x => [true,f x])
    (bitsCons (const true) (bitsCons hf (const []))).computableInPolyTime
  have he : (fun x => taggedOracle (fun _ => False) [true,f x]) =
      (fun x => f x = true) := by
    funext x
    rfl
  rw [he] at h
  exact ⟨_,h⟩

end APSCounting893.Main
end Component_66

section Component_67
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
/-- Keep the input and exponents, and ask whether that coefficient is zero. -/
def supportCoefficientZeroQuery (w : Word) : Word :=
  encodeNat (coefficientQueryHead w).length++coefficientQueryHead w++
    encodeList encodeNat (coefficientQueryExponentData w).1++
    CoefficientPart.numerator.encode++encodeNat 0
lemma support_coefficient_zero_query_native :
    ComputableTidilyInPolyTime supportCoefficientZeroQuery encBits encBits := by
  have hh:=native_coefficient_query_head_tail.1
  have hHeadLength:=unary_to_binary.comp (length_bits.comp hh)
  have hFirst:=bitsAppend (native_encodeNat.comp hHeadLength) hh
  have hExponents:=(native_encodeList encNat encodeNat native_encodeNat).comp
    native_coefficient_query_exponent_data.fst'
  exact bitsAppend (bitsAppend (bitsAppend hFirst hExponents)
    (const CoefficientPart.numerator.encode)) (const (encodeNat 0))
lemma support_coefficient_zero_query_code (x : Word) (e : Fin 4 →₀ ℕ)
    (part : CoefficientPart) (q : ℕ) :
    supportCoefficientZeroQuery (coefficientQuery x e part q)=coefficientQuery x e .numerator 0 := by
  unfold supportCoefficientZeroQuery
  rw [(coefficient_query_head_tail_code x e part q).1,coefficient_query_exponent_data_code]
  rfl
def supportCoefficientPartCheck (tag : ℕ) (w : Word) : Bool :=
  coefficientQueryCanonicalValid w &&
    (decide (coefficientQueryBitPosition w=0) && decide (coefficientQueryPartTag w=tag))
lemma support_coefficient_part_check_native (tag : ℕ) :
    ComputableTidilyInPolyTime (supportCoefficientPartCheck tag) encBits encBool :=
  bool_and' native_coefficient_query_canonical_valid
    (bool_and' (decide_eq' native_coefficient_query_bit_position (const 0))
      (decide_eq' native_coefficient_query_part_tag (const tag)))
end APSCounting893.Main
end Component_67

section Component_68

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

lemma trailingCoefficient_eq_of_min {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (k : ℕ)
    (hk : coefficientIn v k p ≠ 0)
    (hmin : ∀ j < k, coefficientIn v j p = 0) :
    trailingCoefficient v p = coefficientIn v k p := by
  classical
  obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v k p).mp hk
  have hs : p.support.Nonempty := ⟨e, he⟩
  rw [trailingCoefficient, dif_pos hs]
  congr 1
  apply le_antisymm
  · apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨e, he, hv⟩
  · by_contra h
    have hlt := Nat.lt_of_not_ge h
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs.image (fun e => e v)))
    have hz := hmin _ hlt
    exact ((coefficientIn_ne_zero_iff v _ p).mpr ⟨d, hd, heq⟩) hz

lemma coefficientIn_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k (MvPolynomial.map f p) =
      MvPolynomial.map f (coefficientIn v k p) := by
  classical
  ext e
  simp only [coefficientIn_coeff, coeff_map]
  split_ifs <;> simp

lemma trailingCoefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (p : MvPolynomial (Fin n) K)
    (hp : MvPolynomial.map f (trailingCoefficient v p) ≠ 0) :
    trailingCoefficient v (MvPolynomial.map f p) =
      MvPolynomial.map f (trailingCoefficient v p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h] at hp
  let k := (p.support.image (fun e => e v)).min' (hs.image _)
  have htc : trailingCoefficient v p = coefficientIn v k p := by
    simp [trailingCoefficient, hs, k]
  rw [htc] at hp ⊢
  rw [← coefficientIn_map] at hp ⊢
  apply trailingCoefficient_eq_of_min v _ k hp
  intro j hj
  rw [coefficientIn_map]
  have hz : coefficientIn v j p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v j p).mp h
    have hkj : k ≤ j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz]

lemma specializeParameters_monomial {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (e : Fin (s + (k + 1)) →₀ ℕ) (a : ℚ) :
    specializeParameters theta (monomial e a) =
      monomial (Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)))
        (algebraMap ℚ K a * ∏ i : Fin s, theta i ^ e (i.castAdd (k + 1))) := by
  classical
  simp only [specializeParameters, eval₂Hom_monomial, RingHom.coe_comp, Function.comp_apply,
    Finsupp.prod_pow]
  rw [Fin.prod_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]
  rw [monomial_eq]
  simp only [Finsupp.prod_pow, Finsupp.equivFunOnFinite_symm_apply_apply]
  simp [map_mul, map_prod, map_pow, mul_assoc]

lemma specializeParameters_coefficientIn {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (v : Fin (k + 1)) (j : ℕ)
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) :
    specializeParameters theta (coefficientIn (v.natAdd s) j p) =
      coefficientIn v j (specializeParameters theta p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [coefficientIn_add, specializeParameters, map_add] at hp hq ⊢
    rw [hp, hq]
  | monomial e a =>
    rw [coefficientIn_monomial, specializeParameters_monomial, coefficientIn_monomial]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs with he
    · rw [specializeParameters_monomial]
      have haux : Finsupp.equivFunOnFinite.symm
          (fun i : Fin (k + 1) => (e - Finsupp.single (v.natAdd s) j) (i.natAdd s)) =
          Finsupp.equivFunOnFinite.symm (fun i : Fin (k + 1) => e (i.natAdd s)) -
            Finsupp.single v j := by
        ext i
        simp [Finsupp.tsub_apply, Finsupp.single_apply, eq_comm]
      rw [haux]
      congr 2
      apply Finset.prod_congr rfl
      intro i _
      have hn : i.castAdd (k + 1) ≠ v.natAdd s := by
        intro h
        have hval := congrArg Fin.val h
        simp at hval
        omega
      simp [Finsupp.tsub_apply, Finsupp.single_apply, hn, Ne.symm hn]
    · simp [specializeParameters]

lemma totalDegree_eval₂_linear {K L : Type} [CommRing K] [CommRing L] {n m : ℕ}
    (f : K →+* L) (g : Fin n → MvPolynomial (Fin m) L)
    (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial (Fin n) K) :
    (eval₂Hom (MvPolynomial.C.comp f) g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro e he
  rw [eval₂Hom_monomial]
  apply (totalDegree_mul _ _).trans
  simp only [RingHom.coe_comp, Function.comp_apply, totalDegree_C, zero_add]
  rw [Finsupp.prod_pow]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans (Finset.sum_le_sum (fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))))
  simpa [Finsupp.sum_fintype] using (le_totalDegree he)

lemma specializeParameters_trailingCoefficient {K : Type} [Field K] [Algebra ℚ K]
    {s k : ℕ} (theta : Fin s → K) (v : Fin (k + 1))
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ)
    (hp : specializeParameters theta (trailingCoefficient (v.natAdd s) p) ≠ 0) :
    specializeParameters theta (trailingCoefficient (v.natAdd s) p) =
      trailingCoefficient v (specializeParameters theta p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h, specializeParameters] at hp
  let j := (p.support.image (fun e => e (v.natAdd s))).min' (hs.image _)
  have htc : trailingCoefficient (v.natAdd s) p = coefficientIn (v.natAdd s) j p := by
    simp [trailingCoefficient, hs, j]
  rw [htc, specializeParameters_coefficientIn] at hp ⊢
  symm
  apply trailingCoefficient_eq_of_min v _ j hp
  intro i hi
  rw [← specializeParameters_coefficientIn]
  have hz : coefficientIn (v.natAdd s) i p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff (v.natAdd s) i p).mp h
    have hji : j ≤ i := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz, specializeParameters]

lemma specialization_nonzero_witness {s k : ℕ}
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) (hp : p ≠ 0) :
    ∃ A : MvPolynomial (Fin s) ℚ,
      A ≠ 0 ∧ A.totalDegree ≤ p.totalDegree ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K),
        eval₂ (algebraMap ℚ K) theta A ≠ 0 → specializeParameters theta p ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x : Fin (s + (k + 1)) → ℚ, eval x p ≠ 0 := by
    by_contra h
    push_neg at h
    apply hp
    apply MvPolynomial.funext
    intro x
    simpa using h x
  let z : Fin (k + 1) → ℚ := fun i => x (i.natAdd s)
  let freeze : MvPolynomial (Fin (s + (k + 1))) ℚ →+* MvPolynomial (Fin s) ℚ :=
    eval₂Hom C (Fin.addCases X (fun i => C (z i)))
  have commute (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K) :
      (eval₂Hom (algebraMap ℚ K) theta).comp freeze =
        (eval₂Hom (RingHom.id K) (fun i => algebraMap ℚ K (z i))).comp
          (eval₂Hom (C.comp (algebraMap ℚ K)) (Fin.addCases (fun i => C (theta i)) X)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp [freeze]
    · intro i
      refine Fin.addCases ?_ ?_ i
      · intro j; simp [freeze]
      · intro j; simp [freeze]
  refine ⟨freeze p, ?_, ?_, ?_⟩
  · intro h
    have hcomp : (eval₂Hom (RingHom.id ℚ) (fun i => x (i.castAdd (k + 1)))).comp freeze =
        eval₂Hom (RingHom.id ℚ) x := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp [freeze]
      · intro i
        refine Fin.addCases ?_ ?_ i
        · intro j; simp [freeze]
        · intro j; simp [freeze, z]
    apply hx
    change (eval₂Hom (RingHom.id ℚ) x) p = 0
    rw [← hcomp, RingHom.comp_apply, h, map_zero]
  · apply totalDegree_eval₂_linear (RingHom.id ℚ)
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro j; simp
    · intro j; simp
  · intro K _ _ theta hA hz
    apply hA
    change (eval₂Hom (algebraMap ℚ K) theta) (freeze p) = 0
    rw [← RingHom.comp_apply, commute K theta, RingHom.comp_apply]
    change (eval₂Hom (RingHom.id K) (fun i => algebraMap ℚ K (z i)))
      (specializeParameters theta p) = 0
    rw [hz, map_zero]

lemma nestedTrailing_specialization_aux {s k : ℕ}
    (order : List (Fin (k + 1)))
    (p : MvPolynomial (Fin (s + (k + 1))) ℚ) (hp : p ≠ 0) :
    ∃ A : Fin order.length → MvPolynomial (Fin s) ℚ,
      (∀ i, A i ≠ 0 ∧ (A i).totalDegree ≤ p.totalDegree) ∧
      ∀ (K : Type) [Field K] [Algebra ℚ K] (theta : Fin s → K),
        (∀ i, eval₂ (algebraMap ℚ K) theta (A i) ≠ 0) →
        specializeParameters theta (nestedTrailing (order.map (Fin.natAdd s)) p) =
          nestedTrailing order (specializeParameters theta p) := by
  classical
  induction order generalizing p with
  | nil =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · exact fun i => Fin.elim0 i
    · intro K _ _ theta h
      rfl
  | cons v order ih =>
    let q := trailingCoefficient (v.natAdd s) p
    have hq : q ≠ 0 := trailingCoefficient_ne_zero _ _ hp
    obtain ⟨a, ha, had, haw⟩ := specialization_nonzero_witness q hq
    obtain ⟨B, hB, hBw⟩ := ih q hq
    refine ⟨Fin.cons a B, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using And.intro ha (had.trans (trailingCoefficient_totalDegree_le _ _))
      · simpa using And.intro (hB j).1
          ((hB j).2.trans (trailingCoefficient_totalDegree_le _ _))
    · intro K _ _ theta hA
      have hqa : specializeParameters theta q ≠ 0 := haw K theta (by simpa using hA 0)
      have htc := specializeParameters_trailingCoefficient theta v p hqa
      have htail : ∀ i, eval₂ (algebraMap ℚ K) theta (B i) ≠ 0 := by
        intro i; simpa using hA i.succ
      have hrec := hBw K theta htail
      change specializeParameters theta (nestedTrailing (order.map (Fin.natAdd s)) q) =
        nestedTrailing order (trailingCoefficient v (specializeParameters theta p))
      rw [← htc]
      exact hrec

end APSCounting893.Main
end Component_68

section Component_69
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma coefficientIn_zero_pattern {K L : Type} [CommRing K] [CommRing L]
    {n : ℕ} (v : Fin n) (j : ℕ)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) L)
    (hZero : ∀ e,p.coeff e=0 ↔ q.coeff e=0) :
    ∀ e,(coefficientIn v j p).coeff e=0 ↔ (coefficientIn v j q).coeff e=0 := by
  intro e
  rw [coefficientIn_coeff,coefficientIn_coeff]
  split_ifs <;> simp only [hZero,iff_self]
lemma trailingCoefficient_zero_pattern {K L : Type} [CommRing K] [CommRing L]
    {n : ℕ} (v : Fin n)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) L)
    (hZero : ∀ e,p.coeff e=0 ↔ q.coeff e=0) :
    ∀ e,(trailingCoefficient v p).coeff e=0 ↔ (trailingCoefficient v q).coeff e=0 := by
  classical
  have hSupport : p.support=q.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff,not_congr (hZero e)]
  intro e
  simp only [trailingCoefficient,hSupport]
  split_ifs with h
  · exact coefficientIn_zero_pattern v _ p q hZero e
  · simp
lemma trailing_zero_support_invariant {K L : Type} [CommRing K] [CommRing L]
    {n : ℕ} (order : List (Fin n)) (horder : order.Nodup)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) L)
    (hZero : ∀ e,p.coeff e=0 ↔ q.coeff e=0) :
    MvPolynomial.eval (fun _ => (0 : K)) (nestedTrailing order p)=0 ↔
      MvPolynomial.eval (fun _ => (0 : L)) (nestedTrailing order q)=0 := by
  induction order generalizing p q with
  | nil => simpa only [nestedTrailing,List.foldl_nil,MvPolynomial.eval_zero',MvPolynomial.constantCoeff_eq] using hZero 0
  | cons v vs ih =>
      change MvPolynomial.eval (fun _ => (0 : K))
        (nestedTrailing vs (trailingCoefficient v p))=0 ↔ _
      exact ih (List.nodup_cons.mp horder).2 (trailingCoefficient v p)
        (trailingCoefficient v q) (trailingCoefficient_zero_pattern v p q hZero)
end APSCounting893.Main
end Component_69

section Component_70
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def supportPolynomialShadow {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) ℚ :=
  ∑ e∈p.support,MvPolynomial.monomial e 1
open Classical in
lemma support_polynomial_shadow_coeff {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (supportPolynomialShadow p).coeff e=if p.coeff e=0 then 0 else 1 := by
  classical
  unfold supportPolynomialShadow
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [MvPolynomial.mem_support_iff]
  by_cases h:p.coeff e=0 <;> simp [h]
lemma support_polynomial_shadow_support {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) : (supportPolynomialShadow p).support=p.support := by
  classical
  ext e
  rw [MvPolynomial.mem_support_iff,MvPolynomial.mem_support_iff,support_polynomial_shadow_coeff]
  by_cases h:p.coeff e=0 <;> simp [h]
lemma support_polynomial_shadow_degree {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) : (supportPolynomialShadow p).totalDegree=p.totalDegree := by
  classical
  simp only [MvPolynomial.totalDegree,support_polynomial_shadow_support]
lemma support_polynomial_shadow_nonzero {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (hp:p≠0) : supportPolynomialShadow p≠0 := by
  intro h
  have hs:=support_polynomial_shadow_support p
  rw [h,MvPolynomial.support_zero] at hs
  exact hp (MvPolynomial.support_eq_empty.mp hs.symm)
lemma support_polynomial_shadow_trailing {K : Type} [CommRing K] {n : ℕ}
    (order : List (Fin n)) (horder:order.Nodup) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.eval (fun _=>(0:K)) (nestedTrailing order p)=0 ↔
      MvPolynomial.eval (fun _=>(0:ℚ)) (nestedTrailing order (supportPolynomialShadow p))=0 := by
  apply trailing_zero_support_invariant order horder
  intro e
  rw [support_polynomial_shadow_coeff]
  by_cases h:p.coeff e=0 <;> simp [h]
end APSCounting893.Main
end Component_70

section Component_71
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
open Classical in
noncomputable def coefficientExponentBox (D : ℕ) : Finset (Fin 4 →₀ ℕ) :=
  (Fintype.piFinset (fun _ : Fin 4 => Finset.range (D+1))).map Finsupp.equivFunOnFinite.symm.toEmbedding
lemma mem_coefficient_exponent_box (D : ℕ) (e : Fin 4 →₀ ℕ) :
    e∈coefficientExponentBox D ↔ ∀ i,e i≤D := by
  classical
  simp only [coefficientExponentBox,Finset.mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨v,hv,rfl⟩ i
    simpa only [Finsupp.coe_equivFunOnFinite_symm,Nat.lt_succ_iff] using
      (Finset.mem_range.mp (Fintype.mem_piFinset.mp hv i))
  · intro h
    refine ⟨fun i => e i,Fintype.mem_piFinset.mpr (fun i => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (h i))),?_⟩
    exact Finsupp.equivFunOnFinite.symm_apply_apply e
open Classical in
noncomputable def boxSupportPolynomial (Z : Language) (D : ℕ) (x : Word) : MvPolynomial (Fin 4) ℚ :=
  ∑ e∈(coefficientExponentBox D).filter (fun e => ¬Z (coefficientQuery x e .numerator 0)),
    MvPolynomial.monomial e 1
open Classical in
lemma box_support_polynomial_coeff (Z : Language) (D : ℕ) (x : Word) (e : Fin 4 →₀ ℕ) :
    (boxSupportPolynomial Z D x).coeff e =
      if (∀ i,e i≤D) ∧ ¬Z (coefficientQuery x e .numerator 0) then 1 else 0 := by
  classical
  unfold boxSupportPolynomial
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter]
  by_cases hMem : e∈coefficientExponentBox D
  · have hAll := (mem_coefficient_exponent_box D e).mp hMem
    simp [hMem,hAll]
  · have hNot : ¬(∀ i,e i≤D) := fun h => hMem ((mem_coefficient_exponent_box D e).mpr h)
    simp [hMem,hNot]
lemma box_support_polynomial_degree (Z : Language) (D : ℕ) (x : Word) :
    (boxSupportPolynomial Z D x).totalDegree≤4*D := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro e he
  have hNe := MvPolynomial.mem_support_iff.mp he
  rw [box_support_polynomial_coeff] at hNe
  have hBox : ∀ i,e i≤D := by
    split_ifs at hNe with h
    · exact h.1
    · exact (hNe rfl).elim
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hBox i)
  have hsum : e.sum (fun _ a => a)=∑ i : Fin 4,e i :=
    e.sum_fintype (fun _ a => a) (by intro _;rfl)
  rw [hsum]
  simpa using hh
lemma box_support_polynomial_zero_pattern {K : Type} [CommRing K]
    (Z : Language) (D : ℕ) (x : Word) (p : MvPolynomial (Fin 4) K)
    (hD : p.totalDegree≤D)
    (hZero : ∀ e,Z (coefficientQuery x e .numerator 0) ↔ p.coeff e=0) :
    ∀ e,(boxSupportPolynomial Z D x).coeff e=0 ↔ p.coeff e=0 := by
  classical
  intro e
  rw [box_support_polynomial_coeff,hZero]
  by_cases hBox : ∀ i,e i≤D
  · by_cases hz : p.coeff e=0 <;> simp [hBox,hz]
  · have hz : p.coeff e=0 := by
      by_contra hNe
      apply hBox
      intro i
      exact (MvPolynomial.le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr hNe)).trans
        ((MvPolynomial.degreeOf_le_totalDegree p i).trans hD)
    simp [hBox,hz]
end APSCounting893.Main
end Component_71

section Component_72
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def coefficientExponentBoxQuery (D : Word → ℕ) (w : Word) : Bool :=
  decide ((coefficientQueryExponentData w).1.getD 0 0≤D (coefficientQueryHead w)) &&
    (decide ((coefficientQueryExponentData w).1.getD 1 0≤D (coefficientQueryHead w)) &&
      (decide ((coefficientQueryExponentData w).1.getD 2 0≤D (coefficientQueryHead w)) &&
        decide ((coefficientQueryExponentData w).1.getD 3 0≤D (coefficientQueryHead w))))
lemma native_coefficient_exponent_box_query (D : Word → ℕ)
    (hD : ComputableTidilyInPolyTime D encBits encNat) :
    ComputableTidilyInPolyTime (coefficientExponentBoxQuery D) encBits encBool := by
  have hExp : ComputableTidilyInPolyTime (fun w : Word => (coefficientQueryExponentData w).1) encBits (encList encNat) := native_coefficient_query_exponent_data.fst'
  have h0 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 0)
  have h1 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 1)
  have h2 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 2)
  have h3 := listGetD_binary (encA:=encNat) (0:ℕ) hExp (const 3)
  have hB := hD.comp native_coefficient_query_head_tail.1
  exact bool_and' (binary_le' h0 hB)
    (bool_and' (binary_le' h1 hB) (bool_and' (binary_le' h2 hB) (binary_le' h3 hB)))
lemma coefficient_exponent_box_query_code (D : Word → ℕ) (x : Word) (e : Fin 4 →₀ ℕ)
    (part : CoefficientPart) (q : ℕ) :
    coefficientExponentBoxQuery D (coefficientQuery x e part q)=true ↔ ∀ i,e i≤D x := by
  classical
  simp only [coefficientExponentBoxQuery,coefficient_query_exponent_data_code,
    (coefficient_query_head_tail_code x e part q).1,Bool.and_eq_true,decide_eq_true_eq]
  have hGet (i : ℕ) (hi : i<4) : (List.ofFn (fun j : Fin 4 => e j)).getD i 0=e ⟨i,hi⟩ := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using hi),List.getElem_ofFn]
  rw [hGet 0 (by decide),hGet 1 (by decide),hGet 2 (by decide),hGet 3 (by decide)]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩ i
    change e (0:Fin 4)≤D x at h0
    change e (1:Fin 4)≤D x at h1
    change e (2:Fin 4)≤D x at h2
    change e (3:Fin 4)≤D x at h3
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
end APSCounting893.Main
end Component_72

section Component_73
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma finite_resultant_packed_trailing_test_in_ch_proof
    (B : Word → ℕ) (hB : ComputableTidilyInPolyTime B encBits encNat)
    (A : Language) (hA : InCountingHierarchy A) :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (x field : Word) (K : Type) [CommRing K] (p : MvPolynomial (Fin 4) K),
        p.totalDegree<B x →
        (∀ t : ℕ,A (pairWord (frame x++t.bits) field) ↔
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => t/(B x)^i.val%B x))=0) →
        (L (pairWord x field) ↔ MvPolynomial.eval (fun _ => (0:K)) (nestedTrailing [0,1,2] p)=0) := by
  classical
  let D := fun w : Word => B (unframe w)
  let P := fun w : Word => D w-1
  have hD : ComputableTidilyInPolyTime D encBits encNat := hB.comp ComputableTidilyInPolyTime.unframe
  have hP : ComputableTidilyInPolyTime P encBits encNat := binary_sub' hD (const 1)
  let I : Language := fun w => coefficientExponentBoxQuery P w=true
  have hI : InCountingHierarchy I := native_bool_language_in_ch _ (native_coefficient_exponent_box_query P hP)
  let Z : Language := fun w => ¬I w ∨ A (finiteResultantCoefficientQuery B w)
  have hZ : InCountingHierarchy Z := hI.complement_general.union_general
    (hA.native_preimage_general (finiteResultantCoefficientQuery B) (native_finite_resultant_coefficient_query B hB))
  obtain ⟨L,hL,hTest⟩ := promised_coefficient_trailing_test_in_ch D hD Z hZ
  refine ⟨L,hL,?_⟩
  intro x field K inst p hDeg hPacked
  have hPos : 0<B x := (Nat.zero_le _).trans_lt hDeg
  have hDv : D (pairWord x field)=B x := by simp only [D,unframe_pairWord]
  have hPv : P (pairWord x field)=B x-1 := by simp only [P,hDv]
  apply hTest (pairWord x field) K p (by rw [hDv];exact hDeg.le)
  intro e
  change (¬coefficientExponentBoxQuery P (coefficientQuery (pairWord x field) e .numerator 0)=true ∨
    A (finiteResultantCoefficientQuery B (coefficientQuery (pairWord x field) e .numerator 0))) ↔ _
  rw [coefficient_exponent_box_query_code,hPv,finite_resultant_coefficient_query_code]
  by_cases hBox : ∀ i,e i≤B x-1
  · simp only [hBox,forall_const,not_true_eq_false,false_or]
    have hSmall (i : Fin 4) : e i<B x := by have := hBox i;omega
    rw [hPacked,finite_resultant_query_digits (B x) hPos e hSmall]
  · have hz : p.coeff e=0 := by
      by_contra hNe
      apply hBox
      intro i
      have hi := ((MvPolynomial.le_degreeOf_of_mem_support i (MvPolynomial.mem_support_iff.mpr hNe)).trans
        (MvPolynomial.degreeOf_le_totalDegree p i)).trans_lt hDeg
      omega
    simp only [hBox,not_false_eq_true,true_or,hz]
end APSCounting893.Main
end Component_73

section Component_74
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial Turing.MultiTapeTM
lemma generator_sampled_resultant_trailing_test_in_ch_proof :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        let x := frame (C.encode++encodeList encodeInt xs)++b.bits
        let delta := 2^(C.gates.length+1)
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
            f.Monic → 0<f.natDegree →
            let rho : Polynomial ℤ →+* AdjoinRoot f :=
              (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
            let params := fun j => rho (sampleBasisPolynomial ℤ xs b j)
            let R := auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
              (fun j : Fin n => params j.val) (fun j : Fin n => params (n+j.val))
              (fun j : Fin (n+1) => params (n+n+j.val)) (fun _ => delta)
            L (pairWord x (encodeNat p++encodeList encodeNat
              ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
                MvPolynomial.eval (fun _ => (0:AdjoinRoot f)) (nestedTrailing [0,1,2] R)=0 := by
  obtain ⟨N,D,B,degree,hN,hD,hB,hDegree,hData⟩ := native_generator_resultant_metadata
  obtain ⟨A,hA,hCoefficients⟩ := generator_sampled_resultant_coefficient_language_proof N D B degree hN hD hB hDegree
  obtain ⟨L,hL,hTest⟩ := finite_resultant_packed_trailing_test_in_ch_proof B hB A hA
  refine ⟨L,hL,?_⟩
  intro n C xs b hOutput hValid hNoDiv
  try dsimp only
  intro F hFQ p hp f hf hfDeg
  try dsimp only
  let x := frame (C.encode++encodeList encodeInt xs)++b.bits
  let delta := 2^(C.gates.length+1)
  let rho : Polynomial ℤ →+* AdjoinRoot f :=
    (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
  let params := fun j => rho (sampleBasisPolynomial ℤ xs b j)
  let R := auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
    (fun j : Fin n => params j.val) (fun j : Fin n => params (n+j.val))
    (fun j : Fin (n+1) => params (n+n+j.val)) (fun _ => delta)
  obtain ⟨hNv,hDv,hDeg,hLast,hLength,hFive,hBound⟩ := hData n C xs b hOutput hValid
  have hFD (j : Fin (n+1)) : (F j).totalDegree≤delta :=
    generator_integer_lift_degree C hValid hNoDiv (Fin.cast hOutput.symm j) (F j) (hFQ j)
  have hPacked := hCoefficients n C xs b hOutput hValid hNoDiv
    hNv hDv hDeg hLast hLength hFive hBound F hFQ hFD p hp f hf hfDeg
  have hDelta : 0<delta := by dsimp [delta];positivity
  have hRD := auxiliary_resultant_degree_sum_bound
    (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
    (fun j : Fin n => params j.val) (fun j : Fin n => params (n+j.val))
    (fun j : Fin (n+1) => params (n+n+j.val)) (fun _ => delta) (fun _ => hDelta)
  have hRB : R.totalDegree<B x := hRD.trans_lt
    ((Nat.mul_le_mul_right _ (by omega : n+(n+1)≤b+(n+(n+1))+1)).trans_lt hBound)
  exact hTest x (encodeNat p++encodeList encodeNat
    ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val))) (AdjoinRoot f) R hRB hPacked
end APSCounting893.Main
end Component_74

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ L : Language,InCountingHierarchy L ∧
      ∀ (n : ℕ) (C : ArithmeticCircuit n) (xs : List ℤ) (b : ℕ)
        (hOutput : C.outputs.length=n+1),
        ValidCircuit .rational C →
        (∀ g ∈ C.gates,match g with | .div _ _ => False | _ => True) →
        let x := frame (C.encode++encodeList encodeInt xs)++b.bits
        let delta := 2^(C.gates.length+1)
        ∀ F : Fin (n+1) → MvPolynomial (Fin n) ℤ,
          (∀ j,MvPolynomial.map (Int.castRingHom ℚ) (F j)=
            circuitPolynomials .rational C (Fin.cast hOutput.symm j)) →
          ∀ (p : ℕ) (hp : p.Prime) (f : Polynomial (ZMod p)),
            f.Monic → 0<f.natDegree →
            let rho : Polynomial ℤ →+* AdjoinRoot f :=
              (AdjoinRoot.mk f).comp (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
            let params := fun j => rho ((@Polynomial.ofFn ℤ _ (fun a b => Classical.propDecidable (a=b)) b (fun r : Fin b => (xs[j*b+r.val]?).getD 0)))
            let R := auxiliaryResultant (fun j => MvPolynomial.map (rho.comp Polynomial.C) (F j))
              (fun j : Fin n => params j.val) (fun j : Fin n => params (n+j.val))
              (fun j : Fin (n+1) => params (n+n+j.val)) (fun _ => delta)
            L (pairWord x (encodeNat p++encodeList encodeNat
              ((List.range (f.natDegree+1)).map (fun i => (f.coeff i).val)))) ↔
                MvPolynomial.eval (fun _ => (0:AdjoinRoot f)) (nestedTrailing [0,1,2] R)=0 := by
  exact generator_sampled_resultant_trailing_test_in_ch_proof

