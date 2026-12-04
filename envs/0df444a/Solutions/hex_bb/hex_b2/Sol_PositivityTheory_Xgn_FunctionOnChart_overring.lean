-- Prove2me | solution 1 for PositivityTheory.Xgn.FunctionOnChart.overring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:32:49.073738+00:00
-- url     : https://prove2.me/submissions/77fa431a-fa5b-4f6c-8357-628e1cb83ab4

import Mathlib
import Definitions.hex_8e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFreeIntegralModelsStatement
import Definitions.hex_7c.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyCoordIdealStatement
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_15.hex_f4.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsFunctionOnChart
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.FunctionOnChart
namespace PositivityTheory.Xgn.FunctionOnChart
theorem _root_.solution {R₀ R Ω : Type} [CommRing R₀] [IsDomain R₀] [CommRing R] [IsDomain R] [Field Ω]
    [Algebra R₀ Ω] [Algebra R Ω] [IsIntegrallyClosed R₀] [IsFractionRing R₀ Ω]
    (hinj : Function.Injective (algebraMap R Ω))
    (hle : ∀ x : R₀, ∃ r : R, algebraMap R Ω r = algebraMap R₀ Ω x)
    (hden : ∀ r : R, ∃ (s x : R₀) (u : R), algebraMap R₀ Ω s * algebraMap R Ω u = 1 ∧
      algebraMap R Ω r * algebraMap R₀ Ω s = algebraMap R₀ Ω x) :
    IsIntegrallyClosed R ∧ IsFractionRing R Ω := by
  choose φ hφ using hle
  let f : R₀ →+* R :=
    { toFun := φ
      map_one' := hinj (by rw [hφ, map_one, map_one])
      map_zero' := hinj (by rw [hφ, map_zero, map_zero])
      map_mul' := fun a b => hinj (by rw [hφ, map_mul, map_mul, hφ, hφ])
      map_add' := fun a b => hinj (by rw [hφ, map_add, map_add, hφ, hφ]) }
  have hf : ∀ x, algebraMap R Ω (f x) = algebraMap R₀ Ω x := hφ
  clear_value f
  have hfi : Function.Injective f := fun a b h => IsFractionRing.injective R₀ Ω (by rw [← hf, ← hf, h])
  let M : Submonoid R₀ := (IsUnit.submonoid R).comap f
  have hM : M ≤ nonZeroDivisors R₀ := fun s hs =>
    mem_nonZeroDivisors_of_ne_zero fun h => by
      have hu : IsUnit (f s) := hs
      rw [h, map_zero] at hu
      exact not_isUnit_zero hu
  letI : Algebra R₀ R := f.toAlgebra
  have hloc : IsLocalization M R := by
    refine (isLocalization_iff _ _).2 ⟨fun s => s.2, fun z => ?_, fun {x z} h => ⟨1, by rw [hfi h]⟩⟩
    obtain ⟨s, x, u, hu, hx⟩ := hden z
    have hs : IsUnit (f s) := IsUnit.of_mul_eq_one u (hinj (by rw [map_mul, hf, hu, map_one]))
    refine ⟨(x, ⟨s, hs⟩), hinj ?_⟩
    change algebraMap R Ω (z * f s) = algebraMap R Ω (f x)
    rw [map_mul, hf, hf, hx]
  haveI : FaithfulSMul R Ω := (faithfulSMul_iff_algebraMap_injective R Ω).2 hinj
  refine ⟨isIntegrallyClosed_of_isLocalization R M hM, IsFractionRing.of_field _ _ fun ω => ?_⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R₀) ω
  exact ⟨f a, f b, by rw [hf, hf]⟩
end PositivityTheory.Xgn.FunctionOnChart
