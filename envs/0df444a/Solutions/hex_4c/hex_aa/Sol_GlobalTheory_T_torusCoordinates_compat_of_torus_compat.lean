-- Prove2me | solution 1 for GlobalTheory.T.torusCoordinates_compat_of_torus_compat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:13:33.875489+00:00
-- url     : https://prove2.me/submissions/11b75d20-8a72-42cc-a6b3-23368a059f49

import Mathlib
import Definitions.hex_27.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinatesCompatOfTorusCompat
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_88.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinatesCompatOfTorusCompatStatement
import Theorems.hex_b4.hex_05.Thm_GlobalTheory_gtCoord_compat_of_torusCompat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalFnsSt → ∀ (R : Type) [CommRing R] [IsDomain R] (I : Ideal R) (D : DegPre R) (e : ℕ) (G : Over (Spec (CommRingCat.of R))) [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G) (g' : GtCoord I D (e + 1) G), thickMap R I e G ≫ g'.pG.left = g.pG.left → TorusCompat (thickTrans R I e) (thickMap R I e G) g.i g'.i → ∀ χ, LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ (g'.t χ) (thickMap R I e G)) (g.t χ) := by
  first | exact @GlobalTheory.gtCoord_compat_of_torusCompat | exact GlobalTheory.gtCoord_compat_of_torusCompat | (intros; apply GlobalTheory.gtCoord_compat_of_torusCompat <;> assumption)
end _root_.GlobalTheory.T
