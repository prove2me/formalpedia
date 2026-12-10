-- Prove2me | solution 2 for GlobalTheory.T.existsArcFamilyPointWithFrames_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T11:48:49.471549+00:00
-- url     : https://prove2.me/submissions/79f258df-10b1-4617-b433-1eb5fe47ae18

import Mathlib
import Definitions.hex_32.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsArcFamilyPointWithFramesProof
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_b0.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsArcFamilyPointWithFramesProofStatement
import Theorems.hex_38.hex_eb.Thm_GlobalTheory_arcFam_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.LN.ArcFamSt := by
  first | exact @GlobalTheory.arcFam_closed | exact GlobalTheory.arcFam_closed | (intros; apply GlobalTheory.arcFam_closed <;> assumption)
end _root_.GlobalTheory.T
