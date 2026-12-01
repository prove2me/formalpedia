-- Prove2me | solution 1 for APSCounting893.Main.finite_parameter_curve_residue_coverage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:57:47.159262+00:00
-- url     : https://prove2.me/submissions/67aed278-71a5-4b0b-904f-f347ed8e9c60

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Mathlib.RingTheory.Valuation.LocalSubring
import Theorems.hex_94.hex_75.Thm_APSCounting893_Main_finite_curve_prescribed_laurent_branch
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma integral_parameter_algebra_lift {K B : Type} [Field K] (D : LaurentValuationData K)
    [CommRing B] [Algebra (Polynomial K) B] [Module.Finite (Polynomial K) B]
    (φ : B →+* AlgebraicLaurentField K)
    (hBase : φ.comp (algebraMap (Polynomial K) B) = D.ring.subtype.comp D.polynomialMap) :
    ∃ lift : B →+* D.ring, D.ring.subtype.comp lift = φ ∧
      lift.comp (algebraMap (Polynomial K) B) = D.polynomialMap := by
  have hMem (b : B) : φ b ∈ D.ring := by
    have hb : (algebraMap (Polynomial K) B).IsIntegralElem b :=
      (Algebra.IsIntegral.isIntegral b : IsIntegral (Polynomial K) b)
    have hMapped := hb.map φ
    rw [hBase] at hMapped
    have hInt : D.ring.subtype.IsIntegralElem (φ b) := hMapped.of_comp
    change IsIntegral D.ring (φ b) at hInt
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hInt
    change w.val = φ b at hw
    rw [← hw]
    exact w.property
  let lift : B →+* D.ring := φ.codRestrict D.ring.toSubring hMem
  refine ⟨lift, rfl, ?_⟩
  apply RingHom.ext
  intro p
  apply Subtype.ext
  exact RingHom.congr_fun hBase p
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main.LaurentValuationData
lemma parameter_order {K : Type} [Field K] (D : LaurentValuationData K) :
    D.valuation D.parameter.val=1 := by
  change D.valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
    (HahnSeries.single (1 : ℤ) (1 : K)))=1
  rw [D.base_order,HahnSeries.orderTop_single one_ne_zero,WithTop.map_coe]
  norm_num
@[simp] lemma residue_parameter {K : Type} [Field K] (D : LaurentValuationData K) :
    D.residue D.parameter=0 := by
  apply (D.residue_positive D.parameter).mpr
  rw [parameter_order]
  norm_num
lemma polynomial_map_residue {K : Type} [Field K] (D : LaurentValuationData K) (p : Polynomial K) :
    D.residue (D.polynomialMap p)=p.eval 0 := by
  have he : D.residue.comp D.polynomialMap=Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polynomialMap]
    · simp [polynomialMap]
  exact RingHom.congr_fun he p
lemma polynomial_to_laurent_constant {K : Type} [Field K] (c : K) :
    algebraMap (Polynomial K) (LaurentSeries K) (Polynomial.C c)=HahnSeries.C c := by
  change algebraMap (Polynomial K) (LaurentSeries K) (algebraMap K (Polynomial K) c)=_
  rw [HahnSeries.algebraMap_apply',
    ←IsScalarTower.algebraMap_apply K (Polynomial K) (PowerSeries K)]
  simp only [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self,RingHom.id_apply,HahnSeries.ofPowerSeries_C]
lemma polynomial_to_laurent_X {K : Type} [Field K] :
    algebraMap (Polynomial K) (LaurentSeries K) Polynomial.X=HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  exact RatFunc.coe_X
lemma polynomial_map_underlying {K : Type} [Field K] (D : LaurentValuationData K) :
    D.ring.subtype.comp D.polynomialMap=
      (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
        (algebraMap (Polynomial K) (LaurentSeries K)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      coefficient_val,polynomial_to_laurent_constant]
    rfl
  · simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      polynomial_to_laurent_X]
    rfl
lemma polynomial_map_injective {K : Type} [Field K] (D : LaurentValuationData K) :
    Function.Injective D.polynomialMap := by
  have hBase : Function.Injective (algebraMap (Polynomial K) (LaurentSeries K)) := by
    have he : algebraMap (Polynomial K) (LaurentSeries K)=
        (algebraMap (RatFunc K) (LaurentSeries K)).comp (algebraMap (Polynomial K) (RatFunc K)) := by
      apply RingHom.ext
      intro p
      exact IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K) p
    rw [he]
    exact (algebraMap (RatFunc K) (LaurentSeries K)).injective.comp
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have h := (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).injective.comp hBase
  have hComp : Function.Injective (D.ring.subtype.comp D.polynomialMap) := by
    rw [polynomial_map_underlying]
    exact h
  exact fun x y hxy => hComp (congrArg D.ring.subtype hxy)
end APSCounting893.Main.LaurentValuationData
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_parameter_curve_residue_coverage_proof
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (B M : Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.IsTorsionFree (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M] :
    (∀ ρ : M →+* AlgebraicLaurentField K,
      (ρ.comp (algebraMap B M)).comp (algebraMap (Polynomial K) B) =
        D.ring.subtype.comp D.polynomialMap →
      ∃ point : B →ₐ[K] K, point (algebraMap (Polynomial K) B Polynomial.X) = 0 ∧
        ∀ b : B, ∃ w : D.ring, w.val = ρ (algebraMap B M b) ∧ D.residue w = point b) ∧
    (∀ point : B →ₐ[K] K, point (algebraMap (Polynomial K) B Polynomial.X) = 0 →
      ∃ ρ : M →+* AlgebraicLaurentField K, Function.Injective ρ ∧
        (ρ.comp (algebraMap B M)).comp (algebraMap (Polynomial K) B) =
          D.ring.subtype.comp D.polynomialMap ∧
        ∀ b : B, ∃ w : D.ring, w.val = ρ (algebraMap B M b) ∧ D.residue w = point b) := by
  constructor
  · intro ρ hBase
    obtain ⟨lift, hLift, hLiftBase⟩ := integral_parameter_algebra_lift D (ρ.comp (algebraMap B M)) hBase
    have hCoeff (c : K) : lift (algebraMap K B c) = D.coefficient c := by
      have h := RingHom.congr_fun hLiftBase (Polynomial.C c)
      simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C] at h
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) B] at h
      exact h
    let point : B →ₐ[K] K :=
      { D.residue.comp lift with
        commutes' := by
          intro c
          change D.residue (lift (algebraMap K B c)) = c
          rw [hCoeff, D.residue_coefficient] }
    refine ⟨point, ?_, ?_⟩
    · change D.residue (lift (algebraMap (Polynomial K) B Polynomial.X)) = 0
      have h := RingHom.congr_fun hLiftBase Polynomial.X
      simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] at h
      rw [h, D.residue_parameter]
    · intro b
      refine ⟨lift b, ?_, rfl⟩
      exact RingHom.congr_fun hLift b
  · intro point hPoint
    obtain ⟨ρ, hρ, hConstants, hParameter, hResidues⟩ :=
      finite_curve_prescribed_laurent_branch K D B M point hPoint
    refine ⟨ρ, hρ, ?_, hResidues⟩
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, LaurentValuationData.coefficient_val]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K (Polynomial K) B,
        ← IsScalarTower.algebraMap_apply K B M, hConstants]
      rfl
    · simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact hParameter
end APSCounting893.Main
end Component_2

open APSCounting893.Main
set_option maxHeartbeats 100000
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (D : LaurentValuationData K)
    (B M : Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.IsTorsionFree (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M] :
    (∀ ρ : M →+* AlgebraicLaurentField K,
      (ρ.comp (algebraMap B M)).comp (algebraMap (Polynomial K) B) =
        D.ring.subtype.comp D.polynomialMap →
      ∃ point : B →ₐ[K] K, point (algebraMap (Polynomial K) B Polynomial.X) = 0 ∧
        ∀ b : B, ∃ w : D.ring, w.val = ρ (algebraMap B M b) ∧ D.residue w = point b) ∧
    (∀ point : B →ₐ[K] K, point (algebraMap (Polynomial K) B Polynomial.X) = 0 →
      ∃ ρ : M →+* AlgebraicLaurentField K, Function.Injective ρ ∧
        (ρ.comp (algebraMap B M)).comp (algebraMap (Polynomial K) B) =
          D.ring.subtype.comp D.polynomialMap ∧
        ∀ b : B, ∃ w : D.ring, w.val = ρ (algebraMap B M b) ∧ D.residue w = point b) := by
  exact finite_parameter_curve_residue_coverage_proof K D B M

