-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieTw.eps_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:06:59.03722+00:00
-- url     : https://prove2.me/submissions/cef21142-5291-478e-a2f4-93a673ff5baa

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare
import Theorems.hex_02.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_sp_eps_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieTw
namespace GlobalTheory.CompanionTheory.Ar.LieTw
theorem _root_.solution {R : Type} [CommRing R] {T B : Scheme.{0}} (p : Sp (DualNumber R) ⟶ T) (h : T ⟶ B) (y : Sp R ⟶ B)
    (hp : p ≫ h = spMap (algebraMap R (DualNumber R)) ≫ y) (c : R) :
    spMap (epsMul c) ≫ p ≫ h = p ≫ h := by
  rw [hp, ← Category.assoc, sp_eps_alg]
end GlobalTheory.CompanionTheory.Ar.LieTw
