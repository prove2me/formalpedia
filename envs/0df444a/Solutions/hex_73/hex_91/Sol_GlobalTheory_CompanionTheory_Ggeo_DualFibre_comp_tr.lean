-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.DualFibre.comp_tr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:19:09.909794+00:00
-- url     : https://prove2.me/submissions/33f98556-929e-45b1-bdf2-d0fea1dfad5d

import Mathlib
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_ad.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ContinuousOnValue
import Definitions.hex_db.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_AppellHumbertUnifTangentWeilPairing
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSectionsProportionalOfCoordinates
import Definitions.hex_9d.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HolomorphicUniformizationDiffUnique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.DualFibre
variable {A : Over (Sp ℂ)} [GrpObj A]
namespace GlobalTheory.CompanionTheory.Ggeo.DualFibre
theorem _root_.solution (x c : 𝟙_ (Over (Sp ℂ)) ⟶ A) : x ≫ tr c = c * x := by
  rw [tr, MonObj.comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (x ≫ toUnit A) (𝟙 _),
    Category.id_comp]
end GlobalTheory.CompanionTheory.Ggeo.DualFibre
