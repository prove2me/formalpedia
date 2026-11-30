-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFin.unit_end
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:00:17.585283+00:00
-- url     : https://prove2.me/submissions/fed48794-5888-49f5-ac57-729ba02c4748

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChart
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_62.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModulesStatement
import Definitions.hex_f9.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCoverStatement
import Definitions.hex_ce.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChangeStatement
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjectiveStatement
import Definitions.hex_ff.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlueStatement
import Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFin
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieFin
theorem _root_.solution {R A F : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup F] [Module R F]
    [Module A F] [IsScalarTower R A F] {a : R} (h : IsUnit (algebraMap R A a)) :
    IsUnit (algebraMap R (Module.End R F) a) := by
  obtain ⟨u, hu⟩ := h
  have hinv : ∀ y : F, a • ((↑u⁻¹ : A) • y) = y := fun y => by
    rw [← algebraMap_smul A a, ← hu, smul_smul, Units.mul_inv, one_smul]
  have hinv' : ∀ y : F, (↑u⁻¹ : A) • (a • y) = y := fun y => by
    rw [← algebraMap_smul A a y, ← hu, smul_smul, Units.inv_mul, one_smul]
  rw [Module.End.isUnit_iff]
  refine ⟨fun y z hyz => ?_, fun y => ⟨(↑u⁻¹ : A) • y, ?_⟩⟩
  · have : a • y = a • z := by simpa [Module.algebraMap_end_apply] using hyz
    rw [← hinv' y, ← hinv' z, this]
  · simpa [Module.algebraMap_end_apply] using hinv y
end GlobalTheory.CompanionTheory.Ar.LieFin
