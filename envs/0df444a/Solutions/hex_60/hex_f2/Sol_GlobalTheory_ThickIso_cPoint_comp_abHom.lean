-- Prove2me | solution 1 for GlobalTheory.ThickIso.cPoint_comp_abHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:59:49.079798+00:00
-- url     : https://prove2.me/submissions/bb513095-fe00-402c-b16d-cb5484bd5525

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Theorems.hex_00.hex_88.Thm_GlobalTheory_TorusCoordPull_push_cP
import Theorems.hex_4a.hex_39.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_specOf_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
variable (hD : IsPullDeg (RingHom.id R) D D')
namespace GlobalTheory.ThickIso
theorem _root_.solution (T : Over (Spec (CommRingCat.of R))) (χ : D'.X) : cP D' T χ ≫ abHom hD = cP D T (hD.xe χ) := by
  have hs : T.hom ≫ spMap (RingHom.id R) = T.hom := by
    rw [show spMap (RingHom.id R) = 𝟙 _ from specOf_id, Category.comp_id]
  let e : T ⟶ Over.mk (T.hom ≫ spMap (RingHom.id R)) := Over.homMk (𝟙 T.left) (by simp [hs])
  have he : cP D T (hD.xe χ) = e ≫ cP D _ (hD.xe χ) := by
    simp only [cP, ← Category.assoc, toUnit_unique (e ≫ toUnit _) (toUnit T)]
  ext
  rw [he, Over.comp_left, Over.comp_left, abHom_left, ← push_cP hD T χ]
  simp [pushPt, e, abMap]
end GlobalTheory.ThickIso
