-- Prove2me | solution 2 for GlobalTheory.DataRigid.dataRigid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:40:57.877676+00:00
-- url     : https://prove2.me/submissions/2db01658-da08-48f9-8694-ae1ec8d2d8e0

import Mathlib
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BeTransSymmOfWitData
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsWitDataLevelAgree
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_b8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjectiveClosed
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Theorems.hex_12.hex_a1.Thm_GlobalTheory_DataRigid_dataRigid_of_laws
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all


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
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.DataRigid
open GlobalTheory.MatchRigid
namespace GlobalTheory.DataRigid
theorem _root_.solution : DataRigidSt := dataRigid_of_laws GlobalTheory.abelianSchemeLaws_all.1
end GlobalTheory.DataRigid
