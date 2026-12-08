-- Prove2me | solution 1 for GlobalTheory.LevelRigid.all_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:36:48.05265+00:00
-- url     : https://prove2.me/submissions/22dcd2c4-43b6-495b-8ca3-ae32577a664a

import Mathlib
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_9b.hex_e6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_AlphaPair
import Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
import Definitions.hex_70.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_PairingIsoPullback
import Theorems.hex_aa.hex_f2.Thm_GlobalTheory_LevelRigid_weilAdjoint
import Theorems.hex_ff.hex_ee.Thm_GlobalTheory_LevelRigid_halfToFullTorsion
import Theorems.hex_57.hex_1a.Thm_GlobalTheory_LevelRigid_serreFromPoints
import Theorems.hex_3e.hex_ab.Thm_GlobalTheory_LevelRigid_fixesHalfTorsion
import Theorems.hex_9a.hex_8d.Thm_GlobalTheory_AbLaw_FromCube_cube
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_97.hex_1f.Thm_GlobalTheory_AbLaw_FromCube_weilNondeg
import Theorems.hex_3e.hex_00.Thm_GlobalTheory_PairingLevels_Rep_cube
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelRigid
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.LevelRigid
theorem _root_.solution : FixesHalfTorsion ∧ HalfToFullTorsion ∧ SerreFromPoints ∧ WeilAdjoint :=
  have hL : Out.Laws := GlobalTheory.abelianSchemeLaws_all.1
  have hR : WeilAdjoint := weilAdjoint hL.globalFns hL.cube
  ⟨fixesHalfTorsion, halfToFullTorsion hR hL.weil hL.weilNondeg hL.polBaseChange,
    serreFromPoints hL.serre hL.mulN hL.polBaseChange, hR⟩
end GlobalTheory.LevelRigid
