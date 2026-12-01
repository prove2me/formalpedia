-- Prove2me | solution 1 for APSCounting893.Main.generic_field_resultant_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:24:31.31049+00:00
-- url     : https://prove2.me/submissions/825e4b24-2fb1-4e5d-b402-fa310c8c295d

import Mathlib
import Mathlib.Data.Finsupp.Encodable
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Theorems.hex_5b.hex_e7.Thm_APSCounting893_Main_field_good_line_bad_polynomial
import Theorems.hex_07.hex_cd.Thm_APSCounting893_Main_field_normalization_bad_polynomial
import Theorems.hex_69.hex_48.Thm_APSCounting893_Main_field_separating_bad_polynomial
import Theorems.hex_c1.hex_07.Thm_APSCounting893_Main_field_zero_fiber_cardinality
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma finite_set_in_countable_intermediateField
    (k K : Type) [Field k] [Countable k] [Field K] [Algebra k K] (S : Finset K) :
    ∃ L : IntermediateField k K, Countable L ∧ ∀ z ∈ S, z ∈ L := by
  classical
  let T : Set K := S
  letI : Fintype T := S.fintypeCoeSort
  let A : Subalgebra k K := Algebra.adjoin k T
  have hASet : (A : Set K) =
      Set.range (MvPolynomial.aeval ((↑) : T → K) : MvPolynomial T k → K) := by
    change (Algebra.adjoin k T : Set K) = _
    rw [Algebra.adjoin_eq_range]
    rfl
  haveI : Countable (MvPolynomial T k) :=
    (AddMonoidAlgebra.coeffEquiv : MvPolynomial T k ≃ ((T →₀ ℕ) →₀ k)).injective.countable
  haveI : Countable A := (show (A : Set K).Countable by
    rw [hASet]
    exact Set.countable_range _).to_subtype
  haveI : Countable (FractionRing A) :=
    (IsLocalization.mk'_surjective (S := FractionRing A) (nonZeroDivisors A)).countable
  let f : FractionRing A →ₐ[k] K :=
    IsFractionRing.liftAlgHom (g := A.val) Subtype.val_injective
  refine ⟨f.fieldRange,?_,?_⟩
  · exact (show (f.fieldRange : Set K).Countable by
      rw [AlgHom.coe_fieldRange]
      exact Set.countable_range f).to_subtype
  · intro z hz
    have ha : z ∈ A := Algebra.subset_adjoin hz
    refine AlgHom.mem_fieldRange.mpr ⟨algebraMap A (FractionRing A) ⟨z,ha⟩,?_⟩
    change IsFractionRing.lift (g := A.val.toRingHom) Subtype.val_injective
      (algebraMap A (FractionRing A) ⟨z,ha⟩) = z
    exact IsFractionRing.lift_algebraMap (g := A.val.toRingHom) Subtype.val_injective ⟨z,ha⟩
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open Cardinal
lemma exists_algebraically_independent_large_field
    (k K : Type) [Field k] [Countable k] [Field K] [Uncountable K]
    [IsAlgClosed K] [Algebra k K] (n : ℕ) :
    ∃ theta : Fin n → K, AlgebraicIndependent k theta := by
  classical
  obtain ⟨T,hT⟩ := exists_isTranscendenceBasis k K
  have hCard : #K = #T :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      (fun t : T => (t : K)) hT (Cardinal.mk_le_aleph0) Cardinal.aleph0_lt_mk
  have hFinite : #(Fin n) ≤ #T := by
    rw [← hCard]
    exact Cardinal.mk_le_aleph0.trans Cardinal.aleph0_lt_mk.le
  obtain ⟨f⟩ : Nonempty (Fin n ↪ T) := hFinite
  exact ⟨fun i => (f i : K),hT.1.comp f f.injective⟩

lemma generic_field_parameter_avoidance_proof
    (k K : Type) [Field k] [Countable k] [Field K] [Uncountable K]
    [IsAlgClosed K] [Algebra k K] {n : ℕ} {ι : Type} [Fintype ι]
    (x : ι → K) (hx : AlgebraicIndependent k x)
    (P : Finset (MvPolynomial (Fin n) K)) (hP : ∀ p ∈ P, p ≠ 0) :
    ∃ theta : Fin n → K, AlgebraicIndependent k (Sum.elim theta x) ∧
      ∀ p ∈ P, MvPolynomial.eval theta p ≠ 0 := by
  classical
  let S : Finset K := P.biUnion MvPolynomial.coeffs ∪ Finset.univ.image x
  obtain ⟨L,hCount,hContains⟩ := finite_set_in_countable_intermediateField k K S
  letI : Countable L := hCount
  obtain ⟨theta,hIndependent⟩ := exists_algebraically_independent_large_field L K n
  have hRange : Set.range x ⊆ Set.range (algebraMap L K) := by
    rintro z ⟨i,rfl⟩
    refine ⟨⟨x i,hContains _ ?_⟩,rfl⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  refine ⟨theta,hx.sumElim_of_tower hRange hIndependent,?_⟩
  intro p hp hZero
  have hCoeffs : (p.coeffs : Set K) ⊆ Set.range L.subtype := by
    intro z hz
    have hS : z ∈ S := Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨p,hp,hz⟩)
    exact ⟨⟨z,hContains z hS⟩,rfl⟩
  obtain ⟨q,hq⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hCoeffs
  have hEval : MvPolynomial.aeval theta q = 0 := by
    change MvPolynomial.eval₂ L.subtype theta q = 0
    rw [← MvPolynomial.eval_map,hq]
    exact hZero
  have hqZero : q = 0 :=
    hIndependent (hEval.trans (map_zero (MvPolynomial.aeval theta)).symm)
  apply hP p hp
  rw [← hq,hqZero,map_zero]
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma generic_field_resultant_parameters_proof
    (k K : Type) [Field k] [Countable k] [Field K] [Uncountable K]
    [IsAlgClosed K] [Algebra k K] (F : FieldGeometry.ReducedMap K) :
    ∃ (D : FieldGeometry.LineData F) (lam : Affine K (F.n+1)),
      Set.InjOn (fun y : Affine K (F.n+1) => ∑ j, lam j * y j)
        (FieldGeometry.zeroFiber F D.c ∪ {0}) ∧
      AlgebraicIndependent k (Sum.elim lam (Sum.elim D.alpha D.c)) := by
  classical
  obtain ⟨qc,hqc,hqcD,hNorm,hNormProb⟩ := field_normalization_bad_polynomial K F
  let empty : Fin 0 → K := Fin.elim0
  have hEmpty : AlgebraicIndependent k empty :=
    (algebraicIndependent_empty_type_iff (R := k) (x := empty)).mpr (algebraMap k K).injective
  obtain ⟨c,hCIndependent,hCAvoid⟩ :=
    generic_field_parameter_avoidance_proof k K empty hEmpty {qc}
      (by intro p hp; have he : p = qc := Finset.mem_singleton.mp hp; simpa only [he] using hqc)
  have hcIndependent : AlgebraicIndependent k c := hCIndependent.comp Sum.inl Sum.inl_injective
  have hc := hNorm c (hCAvoid qc (Finset.mem_singleton_self _))
  obtain ⟨U,qa,hGoodU,hqa,hqaD,hLine,hLineProb⟩ := field_good_line_bad_polynomial K F c hc
  obtain ⟨alpha,hAlphaIndependent,hAlphaAvoid⟩ :=
    generic_field_parameter_avoidance_proof k K c hcIndependent {qa}
      (by intro p hp; have he : p = qa := Finset.mem_singleton.mp hp; simpa only [he] using hqa)
  have hAlpha := hLine alpha (hAlphaAvoid qa (Finset.mem_singleton_self _))
  obtain ⟨Z,hZ,hZCard⟩ := field_zero_fiber_cardinality K F c hc
  let S : Finset (Affine K (F.n+1)) := insert 0 Z
  have hS : (S : Set _) = FieldGeometry.zeroFiber F c ∪ {0} := by
    ext y
    have hYZ : y ∈ Z ↔ y ∈ FieldGeometry.zeroFiber F c := by
      change y ∈ (Z : Set _) ↔ _
      rw [hZ]
    simp only [S,Finset.mem_coe,Finset.mem_insert,Set.mem_union,Set.mem_singleton_iff,hYZ]
    tauto
  obtain ⟨ql,hql,hqlD,hSep,hSepProb⟩ := field_separating_bad_polynomial K (F.n+1) S
  obtain ⟨lam,hIndependent,hAvoid⟩ :=
    generic_field_parameter_avoidance_proof k K (Sum.elim alpha c) hAlphaIndependent {ql}
      (by intro p hp; have he : p = ql := Finset.mem_singleton.mp hp; simpa only [he] using hql)
  have hSeparation := hSep lam (hAvoid ql (Finset.mem_singleton_self _))
  rw [hS] at hSeparation
  exact ⟨⟨c,hc,U,hGoodU,alpha,hAlpha.1,hAlpha.2⟩,lam,hSeparation,hIndependent⟩
end APSCounting893.Main
end Component_2

open APSCounting893.Main
theorem solution
    (k K : Type) [Field k] [Countable k] [Field K] [Uncountable K]
    [IsAlgClosed K] [Algebra k K] (F : FieldGeometry.ReducedMap K) :
    ∃ (D : FieldGeometry.LineData F) (lam : Affine K (F.n+1)),
      Set.InjOn (fun y : Affine K (F.n+1) => ∑ j, lam j * y j)
        (FieldGeometry.zeroFiber F D.c ∪ {0}) ∧
      AlgebraicIndependent k (Sum.elim lam (Sum.elim D.alpha D.c)) := by
  exact generic_field_resultant_parameters_proof k K F

