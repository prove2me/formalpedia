-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.tanMap_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:55:27.887588+00:00
-- url     : https://prove2.me/submissions/75a73343-c433-4c15-a93b-2a005d1bd71d

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
import Theorems.hex_18.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_pushAt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S}
  {φ : G'.left ⟶ G.left} {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
theorem _root_.solution (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') :
    tanMap h y (1 : epsAt y ⟶ G') = 1 := by
  rw [tanMap_eq, pushAt_one, Hom.one_def, Hom.one_def, ← Category.assoc,
    toUnit_unique (rebase₂ y f ≫ toUnit _) (toUnit _)]
end GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
