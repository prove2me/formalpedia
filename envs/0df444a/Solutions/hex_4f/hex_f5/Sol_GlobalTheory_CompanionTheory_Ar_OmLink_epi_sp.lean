-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OmLink.epi_sp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:29:37.464181+00:00
-- url     : https://prove2.me/submissions/777d2d1d-4d52-4408-96a3-a3fecdbaf11f

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_1c.hex_4c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsOfPolAV
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NatCastSmulMemHtLat
import Definitions.hex_65.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTorsionQuasiFiniteGroupStatement
import Definitions.hex_52.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingPullbackIffStatement
import Definitions.hex_47.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairingStatement
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_1d.hex_10.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FullTorsionIntegrallyClosed
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OmLink
namespace GlobalTheory.CompanionTheory.Ar.OmLink
theorem _root_.solution {K k : Type} [Field K] [Field k] (f : K →+* k) : Epi (spMap f) := by
  have h1 : Flat (spMap f) := by
    let _ := f.toAlgebra
    exact HasRingHomProperty.Spec_iff.2 (show (algebraMap K k).Flat from
      RingHom.flat_algebraMap_iff.2 inferInstance)
  have h2 : Surjective (spMap f) := ⟨fun x => ⟨IsLocalRing.closedPoint k, Subsingleton.elim (α := PrimeSpectrum K) _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _
end GlobalTheory.CompanionTheory.Ar.OmLink
