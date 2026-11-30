-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.BaseChange.linearIndependent_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:53:07.212114+00:00
-- url     : https://prove2.me/submissions/f0ae9b5e-5fc3-406f-9bbc-6761bc778c1b

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
import Definitions.hex_6d.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelOverDvrExtension
import Theorems.hex_de.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Num_BaseChange_linearIndependent_of_closed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.BaseChange
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Num.BaseChange
theorem _root_.solution {O Ω O' Ω' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field Ω] [CharZero Ω] [Algebra O Ω] [CommRing O'] [IsDomain O']
    [Algebra O O'] [Algebra.IsAlgebraic O O'] [Field Ω'] [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω']
    [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω'] (hcl : IsIntegrallyClosedIn O Ω)
    (hinj : Function.Injective (algebraMap O' Ω')) {ι : Type} {e : ι → O'}
    (hli : LinearIndependent O e) :
    LinearIndependent Ω (fun i => algebraMap O' Ω' (e i)) := by
  haveI := hcl
  have hOΩ : Function.Injective (algebraMap O Ω) := IsIntegralClosure.algebraMap_injective O O Ω
  haveI : FaithfulSMul O Ω := (faithfulSMul_iff_algebraMap_injective O Ω).2 hOΩ
  let F := FractionRing O
  letI : Algebra F Ω := FractionRing.liftAlgebra O Ω
  haveI : IsScalarTower O F Ω := FractionRing.isScalarTower_liftAlgebra O Ω
  letI : Algebra F Ω' := ((algebraMap Ω Ω').comp (algebraMap F Ω)).toAlgebra
  haveI : IsScalarTower F Ω Ω' := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower O F Ω' := IsScalarTower.of_algebraMap_eq fun a => by
    change algebraMap O Ω' a = algebraMap Ω Ω' (algebraMap F Ω (algebraMap O F a))
    rw [← IsScalarTower.algebraMap_apply O F Ω, ← IsScalarTower.algebraMap_apply O Ω Ω']
  haveI : CharZero F := RingHom.charZero (algebraMap F Ω)
  have hclosed : ∀ a : Ω, IsAlgebraic F a → a ∈ Set.range (algebraMap F Ω) := by
    intro a ha
    obtain ⟨r, hr, hint⟩ := ((IsFractionRing.isAlgebraic_iff O F Ω).2 ha).exists_integral_multiple
    obtain ⟨c, hc⟩ := (IsIntegrallyClosedIn.isIntegral_iff (R := O) (A := Ω)).1 hint
    have hr' : algebraMap O Ω r ≠ 0 := fun h0 => hr (hOΩ (by rw [h0, map_zero]))
    refine ⟨algebraMap O F c / algebraMap O F r, ?_⟩
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hc,
      Algebra.smul_def]
    field_simp
  have he : ∀ i, IsAlgebraic F (algebraMap O' Ω' (e i)) := fun i =>
    (IsFractionRing.isAlgebraic_iff O F Ω').1
      ((Algebra.IsAlgebraic.isAlgebraic (R := O) (e i)).algHom (IsScalarTower.toAlgHom O O' Ω'))
  have hli' : LinearIndependent O (fun i => algebraMap O' Ω' (e i)) :=
    hli.map' (IsScalarTower.toAlgHom O O' Ω').toLinearMap
      (LinearMap.ker_eq_bot.2 hinj)
  exact linearIndependent_of_closed hclosed he ((LinearIndependent.iff_fractionRing O F).1 hli')
end GlobalTheory.CompanionTheory.Ar.Num.BaseChange
