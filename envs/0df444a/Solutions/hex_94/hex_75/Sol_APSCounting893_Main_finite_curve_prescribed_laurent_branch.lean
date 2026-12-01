-- Prove2me | solution 1 for APSCounting893.Main.finite_curve_prescribed_laurent_branch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:38:45.22531+00:00
-- url     : https://prove2.me/submissions/89e9f93a-6ae5-47a0-bd76-8b59c575ffb9

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Theorems.hex_84.hex_7c.Thm_ValuationSubring_exists_ringHom_comp_eq_of_moduleFinite_of_flat
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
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
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_flat_laurent_residue_lift {K : Type} [Field K]
    (D : LaurentValuationData K)
    (B : Type) [CommRing B] [IsDomain B] [Algebra (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.Flat (Polynomial K) B]
    (φ₀ : B →+* K)
    (hcomp : φ₀.comp (algebraMap (Polynomial K) B)=Polynomial.evalRingHom (0 : K)) :
    ∃ φ : B →+* D.ring,Function.Injective φ ∧
      φ.comp (algebraMap (Polynomial K) B)=D.polynomialMap ∧ D.residue.comp φ=φ₀ := by
  letI : Algebra (Polynomial K) D.ring := D.polynomialMap.toAlgebra
  obtain ⟨φ,hφ,hResidue⟩ :=
    ValuationSubring.exists_ringHom_comp_eq_of_moduleFinite_of_flat D.ring D.residue
      D.residue_surjective φ₀ (by
        rw [hcomp]
        apply RingHom.ext
        intro p
        exact (D.polynomial_map_residue p).symm)
  have hInjective : Function.Injective φ := by
    apply (RingHom.injective_iff_ker_eq_bot φ).mpr
    apply Ideal.eq_bot_of_comap_eq_bot (R:=Polynomial K)
    change RingHom.ker (φ.comp (algebraMap (Polynomial K) B))=⊥
    rw [hφ]
    exact (RingHom.injective_iff_ker_eq_bot D.polynomialMap).mp D.polynomial_map_injective
  exact ⟨φ,hInjective,hφ,hResidue⟩
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_curve_laurent_embedding {K : Type} [Field K]
    (D : LaurentValuationData K) (B M : Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.Flat (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M]
    (φ₀ : B →+* K)
    (hcomp : φ₀.comp (algebraMap (Polynomial K) B)=Polynomial.evalRingHom (0 : K)) :
    ∃ ρ : M →+* AlgebraicLaurentField K,Function.Injective ρ ∧
      (∀ c : K,ρ (algebraMap K M c)=LaurentValuationData.constantEmbedding K c) ∧
      ρ (algebraMap B M (algebraMap (Polynomial K) B Polynomial.X))=D.parameter.val ∧
      ∀ b : B,∃ x : D.ring,x.val=ρ (algebraMap B M b) ∧ D.residue x=φ₀ b := by
  obtain ⟨φ,hInjective,hφ,hResidue⟩ := finite_flat_laurent_residue_lift D B φ₀ hcomp
  let f : B →+* AlgebraicLaurentField K := D.ring.subtype.comp φ
  have hf : Function.Injective f := Subtype.val_injective.comp hInjective
  letI : Algebra B (AlgebraicLaurentField K) := f.toAlgebra
  letI : Module.IsTorsionFree B (AlgebraicLaurentField K) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr hf
  let σ : M →ₐ[B] AlgebraicLaurentField K := IsAlgClosed.lift
  have hσ (b : B) : σ (algebraMap B M b)=f b := σ.commutes b
  refine ⟨σ.toRingHom,σ.toRingHom.injective,?_,?_,?_⟩
  · intro c
    change σ (algebraMap K M c)=_
    rw [IsScalarTower.algebraMap_apply K B M,hσ,IsScalarTower.algebraMap_apply K (Polynomial K) B]
    have hh := RingHom.congr_fun hφ (Polynomial.C c)
    simp only [RingHom.comp_apply,LaurentValuationData.polynomialMap,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C] at hh
    change (φ (algebraMap (Polynomial K) B (Polynomial.C c))).val=_
    rw [hh]
    exact D.coefficient_val c
  · change σ _=_
    rw [hσ]
    have hh := RingHom.congr_fun hφ Polynomial.X
    simp only [RingHom.comp_apply,LaurentValuationData.polynomialMap,Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X] at hh
    change (φ (algebraMap (Polynomial K) B Polynomial.X)).val=D.parameter.val
    rw [hh]
  · intro b
    refine ⟨φ b,?_,RingHom.congr_fun hResidue b⟩
    change (φ b).val=σ (algebraMap B M b)
    exact (hσ b).symm
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma finite_curve_prescribed_laurent_branch_proof
    (K:Type) [Field K] [IsAlgClosed K] (D:LaurentValuationData K)
    (B M:Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.IsTorsionFree (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M]
    (point:B →ₐ[K] K) (hPoint:point (algebraMap (Polynomial K) B Polynomial.X)=0) :
    ∃rho:M →+* AlgebraicLaurentField K,Function.Injective rho ∧
      (∀c:K,rho (algebraMap K M c)=LaurentValuationData.constantEmbedding K c) ∧
      rho (algebraMap B M (algebraMap (Polynomial K) B Polynomial.X))=D.parameter.val ∧
      ∀b:B,∃w:D.ring,w.val=rho (algebraMap B M b) ∧ D.residue w=point b := by
  letI : Module.Flat (Polynomial K) B:=inferInstance
  have hComp:point.toRingHom.comp (algebraMap (Polynomial K) B)=Polynomial.evalRingHom (0:K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,Polynomial.coe_evalRingHom,Polynomial.eval_C]
      rw [←Polynomial.algebraMap_eq,←IsScalarTower.algebraMap_apply K (Polynomial K) B]
      change point (algebraMap K B c)=c
      exact point.commutes c
    · simp only [RingHom.comp_apply,Polynomial.coe_evalRingHom,Polynomial.eval_X]
      exact hPoint
  exact finite_curve_laurent_embedding D B M point.toRingHom hComp
end APSCounting893.Main
end Component_3

open APSCounting893.Main
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
theorem solution
    (K:Type) [Field K] [IsAlgClosed K] (D:LaurentValuationData K)
    (B M:Type) [CommRing B] [IsDomain B] [Field M]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [Module.Finite (Polynomial K) B] [Module.IsTorsionFree (Polynomial K) B]
    [Algebra B M] [Algebra K M] [IsScalarTower K B M]
    [Module.IsTorsionFree B M] [Algebra.IsAlgebraic B M]
    (point:B →ₐ[K] K) (hPoint:point (algebraMap (Polynomial K) B Polynomial.X)=0) :
    ∃rho:M →+* AlgebraicLaurentField K,Function.Injective rho ∧
      (∀c:K,rho (algebraMap K M c)=LaurentValuationData.constantEmbedding K c) ∧
      rho (algebraMap B M (algebraMap (Polynomial K) B Polynomial.X))=D.parameter.val ∧
      ∀b:B,∃w:D.ring,w.val=rho (algebraMap B M b) ∧ D.residue w=point b := by
  exact finite_curve_prescribed_laurent_branch_proof K D B M point hPoint

