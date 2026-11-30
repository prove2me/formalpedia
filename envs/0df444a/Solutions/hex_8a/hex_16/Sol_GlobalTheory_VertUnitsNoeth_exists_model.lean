-- Prove2me | solution 1 for GlobalTheory.VertUnitsNoeth.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:46:50.074137+00:00
-- url     : https://prove2.me/submissions/1820bc93-af02-4667-9085-7f404c523b45

import Mathlib
import Definitions.hex_63.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivConstClosedPts
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_82.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianNormalLocalApprox
import Definitions.hex_80.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianModelOfDivisorOfConstants
import Theorems.hex_cd.hex_cc.Thm_GlobalTheory_NormalApprox_mem_loc_of_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open GlobalTheory GlobalTheory.VertUnitsNoeth
open GlobalTheory.NormalApprox TensorProduct
namespace GlobalTheory.VertUnitsNoeth
theorem _root_.solution {T : Type} [CommRing T] [IsDomain T]
    (E : Type) [CommRing E] [Algebra (Polynomial T) E] [Algebra.Etale (Polynomial T) E]
    (ys : Finset E) (s : T) :
    ∃ S : Finset T, s ∈ loc S ∧ ∃ (EA : Type) (_ : CommRing EA) (_ : Algebra (Polynomial (loc S)) EA)
      (_ : Algebra.Etale (Polynomial (loc S)) EA) (e : EA →+* E),
      e.comp (algebraMap (Polynomial (loc S)) EA) =
        (algebraMap (Polynomial T) E).comp (Polynomial.mapRingHom (loc S).subtype) ∧
      Function.Injective e ∧ ∀ y ∈ ys, y ∈ e.range := by
  classical
  obtain ⟨κ, σ, _, _, P, hP⟩ :=
    (Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero (R := Polynomial T) (S := E)).mp
      inferInstance |>.out
  have hsurj : ∀ y : E, ∃ f : MvPolynomial κ (Polynomial T), MvPolynomial.aeval P.val f = y := by
    intro y
    obtain ⟨f, hf⟩ := P.algebraMap_surjective y
    exact ⟨f, by rw [← hf, Algebra.Generators.algebraMap_apply]⟩
  choose f hf using hsurj
  have hfin : (P.coeffs ∪ ⋃ y ∈ ys, ((f y).coeffs : Set (Polynomial T))).Finite :=
    P.finite_coeffs.union (Set.Finite.biUnion ys.finite_toSet fun y _ => (f y).coeffs.finite_toSet)
  set S : Finset T := insert s (hfin.toFinset.biUnion Polynomial.coeffs) with hS
  have hcoef : ∀ p ∈ P.coeffs ∪ ⋃ y ∈ ys, ((f y).coeffs : Set (Polynomial T)),
      p ∈ (Polynomial.mapRingHom (loc S).subtype).range := by
    intro p hp
    rw [Polynomial.mem_map_range]
    intro n
    by_cases h : p.coeff n = 0
    · rw [h]; exact zero_mem _
    · exact ⟨⟨_, mem_loc_of_mem S (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨p, hfin.mem_toFinset.2 hp, Polynomial.coeff_mem_coeffs h⟩))⟩, rfl⟩
  refine ⟨S, mem_loc_of_mem S (Finset.mem_insert_self _ _), ?_⟩
  letI : Algebra (Polynomial (loc S)) (Polynomial T) := (Polynomial.mapRingHom (loc S).subtype).toAlgebra
  letI : Algebra (Polynomial (loc S)) E :=
    ((algebraMap (Polynomial T) E).comp (algebraMap (Polynomial (loc S)) (Polynomial T))).toAlgebra
  haveI : IsScalarTower (Polynomial (loc S)) (Polynomial T) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : P.HasCoeffs (Polynomial (loc S)) := ⟨fun p hp => hcoef p (Or.inl hp)⟩
  haveI : FaithfulSMul (Polynomial (loc S)) (Polynomial T) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Polynomial.map_injective _ Subtype.val_injective)
  let Q := P.ofHasCoeffs (Polynomial (loc S))
  haveI : Algebra.IsStandardSmoothOfRelativeDimension 0 (Polynomial (loc S))
      (P.ModelOfHasCoeffs (Polynomial (loc S))) :=
    Q.isStandardSmoothOfRelativeDimension (by rw [← hP]; rfl)
  haveI : Algebra.Etale (Polynomial (loc S)) (P.ModelOfHasCoeffs (Polynomial (loc S))) := inferInstance
  let e : P.ModelOfHasCoeffs (Polynomial (loc S)) →+* E :=
    (P.tensorModelOfHasCoeffsEquiv (Polynomial (loc S))).toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := Polynomial (loc S)) (A := Polynomial T)).toRingHom
  have he : ∀ y, e y = P.tensorModelOfHasCoeffsEquiv (Polynomial (loc S)) (1 ⊗ₜ y) := fun _ => rfl
  refine ⟨P.ModelOfHasCoeffs (Polynomial (loc S)), inferInstance, inferInstance, inferInstance, e, ?_, ?_, ?_⟩
  · refine RingHom.ext fun x => ?_
    rw [RingHom.comp_apply, he, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
    have : (algebraMap (Polynomial (loc S)) (Polynomial T) x) ⊗ₜ[Polynomial (loc S)]
        (1 : P.ModelOfHasCoeffs (Polynomial (loc S))) =
        algebraMap (Polynomial T) (Polynomial T ⊗[Polynomial (loc S)] P.ModelOfHasCoeffs (Polynomial (loc S)))
          (algebraMap (Polynomial (loc S)) (Polynomial T) x) := rfl
    rw [this, AlgEquiv.commutes]
    rfl
  · intro a b hab
    have hinj : Function.Injective (Algebra.linearMap (Polynomial (loc S)) (Polynomial T)) :=
      Polynomial.map_injective _ Subtype.val_injective
    have h2 := Module.Flat.rTensor_preserves_injective_linearMap
      (M := P.ModelOfHasCoeffs (Polynomial (loc S))) _ hinj
    have h3 : (1 : Polynomial (loc S)) ⊗ₜ[Polynomial (loc S)] a = 1 ⊗ₜ b := by
      apply h2
      simp only [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
      exact (P.tensorModelOfHasCoeffsEquiv (Polynomial (loc S))).injective hab
    have h4 := congrArg (TensorProduct.lid (Polynomial (loc S)) _) h3
    simpa using h4
  · intro y hy
    have hy' : f y ∈ Set.range (MvPolynomial.map (algebraMap (Polynomial (loc S)) (Polynomial T))) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨a, ha⟩ := hcoef c (Or.inr (Set.mem_biUnion hy hc))
      exact ⟨a, ha⟩
    obtain ⟨g, hg⟩ := hy'
    refine ⟨Ideal.Quotient.mk _ g, ?_⟩
    rw [he, Algebra.Presentation.tensorModelOfHasCoeffsEquiv_tmul, map_one, one_mul,
      ← MvPolynomial.aeval_map_algebraMap (Polynomial T), hg, hf]
end GlobalTheory.VertUnitsNoeth
