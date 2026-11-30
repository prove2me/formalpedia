-- Prove2me | solution 1 for APSCounting893.Main.algebraic_laurent_valuation_residue_model
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T17:20:30.877932+00:00
-- url     : https://prove2.me/submissions/5b7a52c1-f693-4053-ba86-14c3b9de6df6

import Definitions.hex_46.hex_a9.Def_HahnSeries_RamificationBound
import Mathlib
import Theorems.hex_98.hex_e5.Thm_APSCounting893_Main_algebraic_laurent_extended_valuation_model
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open HahnSeries
namespace APSCounting893.Main

noncomputable def nonnegativeHahnRing (K : Type) [Field K] : ValuationSubring (HahnSeries ℚ K) :=
  (AddValuation.toValuation (HahnSeries.addVal ℚ K)).valuationSubring

lemma hahn_coeff_zero_mul_nonnegative {K : Type} [Field K] (x y : HahnSeries ℚ K)
    (hx : 0 ≤ x.orderTop) (hy : 0 ≤ y.orderTop) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  have hxo : 0 ≤ x.order := HahnSeries.zero_le_orderTop_iff.mp hx
  have hyo : 0 ≤ y.order := HahnSeries.zero_le_orderTop_iff.mp hy
  by_cases hxord : x.order = 0
  · by_cases hyord : y.order = 0
    · simpa only [HahnSeries.leadingCoeff_eq, hxord, hyord, add_zero] using HahnSeries.coeff_mul_order_add_order x y
    · have hpos : 0 < y.order := lt_of_le_of_ne hyo (Ne.symm hyord)
      rw [HahnSeries.coeff_eq_zero_of_lt_order hpos, mul_zero]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [HahnSeries.order_mul hx0 hy0, hxord, zero_add]
      exact hpos
  · have hpos : 0 < x.order := lt_of_le_of_ne hxo (Ne.symm hxord)
    rw [HahnSeries.coeff_eq_zero_of_lt_order hpos, zero_mul]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [HahnSeries.order_mul hx0 hy0]
    exact lt_of_lt_of_le hpos (le_add_of_nonneg_right hyo)

noncomputable def hahnResidueHom (K : Type) [Field K] : nonnegativeHahnRing K →+* K where
  toFun x := x.val.coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp
  map_mul' x y := hahn_coeff_zero_mul_nonnegative x.val y.val x.property y.property

noncomputable def hahnConstantLift (K : Type) [Field K] : K →+* nonnegativeHahnRing K where
  toFun c := ⟨HahnSeries.C c, by
    change 0 ≤ (HahnSeries.C c : HahnSeries ℚ K).orderTop
    rw [HahnSeries.zero_le_orderTop_iff, HahnSeries.order_C]⟩
  map_zero' := Subtype.ext HahnSeries.C.map_zero
  map_one' := Subtype.ext HahnSeries.C.map_one
  map_add' a b := Subtype.ext (HahnSeries.C.map_add a b)
  map_mul' a b := Subtype.ext (HahnSeries.C.map_mul a b)

lemma hahnResidue_constant {K : Type} [Field K] (c : K) :
    hahnResidueHom K (hahnConstantLift K c) = c := by simp [hahnResidueHom, hahnConstantLift]

lemma hahnResidue_single_one {K : Type} [Field K] :
    ∃ x : nonnegativeHahnRing K, x.val = HahnSeries.single (1 : ℚ) (1 : K) ∧ hahnResidueHom K x = 0 := by
  refine ⟨⟨HahnSeries.single (1 : ℚ) (1 : K), ?_⟩, rfl, ?_⟩
  · change 0 ≤ (HahnSeries.single (1 : ℚ) (1 : K)).orderTop
    rw [HahnSeries.orderTop_single]
    · norm_num
    · exact one_ne_zero
  · simp [hahnResidueHom, HahnSeries.coeff_single_of_ne]

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma hahn_positive_order_iff_residue_zero {K : Type} [Field K] (x : HahnSeries ℚ K)
    (hx : 0≤x.orderTop) : 0<x.orderTop ↔ x.coeff 0=0 := by
  constructor
  · intro h
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop h
  · intro hres
    by_cases hzero : x=0
    · simp [hzero]
    have hOrder : 0≤x.order := HahnSeries.zero_le_orderTop_iff.mp hx
    have hNe : x.order≠0 := by
      intro h
      have hLead := HahnSeries.leadingCoeff_ne_zero.mpr hzero
      rw [HahnSeries.leadingCoeff_eq,h] at hLead
      exact hLead hres
    exact HahnSeries.zero_lt_orderTop_of_order (lt_of_le_of_ne hOrder (Ne.symm hNe))
lemma hahn_residue_on_valuation_subring {K E : Type} [Field K] [Field E]
    (ψ : E →+* HahnSeries ℚ K) (ι : K →+* E)
    (hConstants : ∀ c : K,ψ (ι c)=HahnSeries.C c)
    (V : ValuationSubring E) (hV : ∀ z : E,z∈V ↔ 0≤(ψ z).orderTop) :
    ∃ ρ : V →+* K,Function.Surjective ρ ∧
      (∀ x : V,ρ x=(ψ x.val).coeff 0) ∧
      (∀ x : V,ρ x=0 ↔ 0<(ψ x.val).orderTop) := by
  let into : V →+* nonnegativeHahnRing K := {
    toFun x := ⟨ψ x.val,(hV x.val).mp x.property⟩
    map_zero' := Subtype.ext ψ.map_zero
    map_one' := Subtype.ext ψ.map_one
    map_add' a b := Subtype.ext (ψ.map_add a b)
    map_mul' a b := Subtype.ext (ψ.map_mul a b) }
  let ρ := (hahnResidueHom K).comp into
  refine ⟨ρ,?_,fun _ => rfl,?_⟩
  · intro c
    have hMember : ι c∈V := by
      apply (hV (ι c)).mpr
      rw [hConstants]
      exact HahnSeries.zero_le_orderTop_iff.mpr (by rw [HahnSeries.order_C])
    refine ⟨⟨ι c,hMember⟩,?_⟩
    change (ψ (ι c)).coeff 0=c
    rw [hConstants,HahnSeries.C_apply,HahnSeries.coeff_single_same]
  · intro x
    change (ψ x.val).coeff 0=0 ↔ 0<(ψ x.val).orderTop
    exact (hahn_positive_order_iff_residue_zero _ ((hV x.val).mp x.property)).symm
lemma hahn_pullback_residue {K E : Type} [Field K] [Field E]
    (ψ : E →+* HahnSeries ℚ K) (ι : K →+* E)
    (hConstants : ∀ c : K,ψ (ι c)=HahnSeries.C c) :
    let V := (nonnegativeHahnRing K).comap ψ
    ∃ ρ : V →+* K,Function.Surjective ρ ∧
      (∀ x : V,ρ x=(ψ x.val).coeff 0) ∧
      (∀ x : V,ρ x=0 ↔ 0<(ψ x.val).orderTop) := by
  exact hahn_residue_on_valuation_subring ψ ι hConstants _ (fun _ => Iff.rfl)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma algebraic_laurent_valuation_residue_model_proof (K : Type) [Field K] [IsAlgClosed K] :
    ∃ (ψ : AlgebraicClosure (LaurentSeries K) →+* HahnSeries ℚ K)
      (v : AddValuation (AlgebraicClosure (LaurentSeries K)) (WithTop ℚ))
      (ρ : (AddValuation.toValuation v).valuationSubring →+* K),
      Function.Injective ψ ∧
      (∀ x : LaurentSeries K,
        ψ (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          HahnSeries.puiseuxRamEmb (K:=K) (by decide : 0 < 1) x) ∧
      (∀ z : AlgebraicClosure (LaurentSeries K),v z=(ψ z).orderTop) ∧
      (∀ x : LaurentSeries K,
        v (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          WithTop.map (fun n : ℤ => (n : ℚ)) x.orderTop) ∧
      Function.Surjective ρ ∧
      (∀ x : (AddValuation.toValuation v).valuationSubring,ρ x=(ψ x.val).coeff 0) ∧
      (∀ x : (AddValuation.toValuation v).valuationSubring,ρ x=0 ↔ 0<v x.val) ∧
      (∀ c : K,∃ x : (AddValuation.toValuation v).valuationSubring,
        x.val=algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) (HahnSeries.C c) ∧ ρ x=c) := by
  obtain ⟨ψ,v,hInjective,hBase,hOrder,hBaseOrder⟩ := algebraic_laurent_extended_valuation_model K
  let V := (AddValuation.toValuation v).valuationSubring
  let ι : K →+* AlgebraicClosure (LaurentSeries K) :=
    (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K))).comp
      (HahnSeries.C : K →+* LaurentSeries K)
  have hConstants (c : K) : ψ (ι c)=HahnSeries.C c := by
    change ψ (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) (HahnSeries.C c))=_
    rw [hBase]
    exact HahnSeries.embDomainRingHom_C
  have hV (z : AlgebraicClosure (LaurentSeries K)) : z∈V ↔ 0≤(ψ z).orderTop := by
    change 0≤v z ↔ 0≤(ψ z).orderTop
    rw [hOrder]
  obtain ⟨ρ,hSurj,hValue,hKernel⟩ := hahn_residue_on_valuation_subring ψ ι hConstants V hV
  refine ⟨ψ,v,ρ,hInjective,hBase,hOrder,hBaseOrder,hSurj,hValue,?_,?_⟩
  · intro x
    simpa only [hOrder] using hKernel x
  · intro c
    have hMember : ι c∈V := by
      apply (hV _).mpr
      rw [hConstants]
      exact HahnSeries.zero_le_orderTop_iff.mpr (by rw [HahnSeries.order_C])
    refine ⟨⟨ι c,hMember⟩,rfl,?_⟩
    rw [hValue]
    change (ψ (ι c)).coeff 0=c
    rw [hConstants,HahnSeries.C_apply,HahnSeries.coeff_single_same]
end APSCounting893.Main
end Component_2

open APSCounting893.Main
theorem solution (K : Type) [Field K] [IsAlgClosed K] :
    ∃ (ψ : AlgebraicClosure (LaurentSeries K) →+* HahnSeries ℚ K)
      (v : AddValuation (AlgebraicClosure (LaurentSeries K)) (WithTop ℚ))
      (ρ : (AddValuation.toValuation v).valuationSubring →+* K),
      Function.Injective ψ ∧
      (∀ x : LaurentSeries K,
        ψ (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          HahnSeries.puiseuxRamEmb (K:=K) (by decide : 0 < 1) x) ∧
      (∀ z : AlgebraicClosure (LaurentSeries K),v z=(ψ z).orderTop) ∧
      (∀ x : LaurentSeries K,
        v (algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) x)=
          WithTop.map (fun n : ℤ => (n : ℚ)) x.orderTop) ∧
      Function.Surjective ρ ∧
      (∀ x : (AddValuation.toValuation v).valuationSubring,ρ x=(ψ x.val).coeff 0) ∧
      (∀ x : (AddValuation.toValuation v).valuationSubring,ρ x=0 ↔ 0<v x.val) ∧
      (∀ c : K,∃ x : (AddValuation.toValuation v).valuationSubring,
        x.val=algebraMap (LaurentSeries K) (AlgebraicClosure (LaurentSeries K)) (HahnSeries.C c) ∧ ρ x=c) := by
  exact APSCounting893.Main.algebraic_laurent_valuation_residue_model_proof K
