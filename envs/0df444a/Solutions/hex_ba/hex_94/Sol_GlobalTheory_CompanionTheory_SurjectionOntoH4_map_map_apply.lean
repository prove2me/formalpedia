-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.map_map_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:27:55.458144+00:00
-- url     : https://prove2.me/submissions/8820577f-4ba0-4efc-bc79-f707227cdf47

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable {K : Type} [CommRing K] {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution (φ : A →ₐ[K] B) (χ : B →ₐ[K] C) (v : Ω[A⁄K]) :
    letI : Algebra A B := φ.toRingHom.toAlgebra
    letI : Algebra B C := χ.toRingHom.toAlgebra
    letI : Algebra A C := (χ.comp φ).toRingHom.toAlgebra
    haveI : IsScalarTower K A B := IsScalarTower.of_algHom φ
    haveI : IsScalarTower K B C := IsScalarTower.of_algHom χ
    haveI : IsScalarTower K A C := IsScalarTower.of_algHom (χ.comp φ)
    KaehlerDifferential.map K K B C (KaehlerDifferential.map K K A B v) = KaehlerDifferential.map K K A C v := by
  letI : Algebra A B := φ.toRingHom.toAlgebra
  letI : Algebra B C := χ.toRingHom.toAlgebra
  letI : Algebra A C := (χ.comp φ).toRingHom.toAlgebra
  haveI : IsScalarTower K A B := IsScalarTower.of_algHom φ
  haveI : IsScalarTower K B C := IsScalarTower.of_algHom χ
  haveI : IsScalarTower K A C := IsScalarTower.of_algHom (χ.comp φ)
  haveI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hs : v ∈ (⊤ : Submodule A Ω[A⁄K]) := trivial
  rw [← KaehlerDifferential.span_range_derivation] at hs
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    simp only [KaehlerDifferential.map_D]
    rfl
  | zero => rw [map_zero, map_zero, map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx =>
    have h1 : KaehlerDifferential.map K K A B (c • x) = algebraMap A B c • KaehlerDifferential.map K K A B x := by
      rw [map_smul]; exact (algebraMap_smul B c _).symm
    rw [h1, map_smul, hx, map_smul]
    exact algebraMap_smul B c _
end GlobalTheory.CompanionTheory.SurjectionOntoH4
