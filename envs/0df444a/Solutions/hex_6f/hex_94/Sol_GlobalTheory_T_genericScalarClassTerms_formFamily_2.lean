-- Prove2me | solution 2 for GlobalTheory.T.genericScalarClassTerms_formFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:56:31.211841+00:00
-- url     : https://prove2.me/submissions/35553200-443e-47ac-b9ff-2dd799a658fa

import Mathlib
import Definitions.hex_a9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericScalarClassTermsFormFamily
import Definitions.hex_a0.hex_03.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_FamilyGroupSumFactorsWeightAmplitude
import Definitions.hex_a7.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GenericScalarClassTermsFormFamilyStatement
import Theorems.hex_43.hex_71.Thm_GlobalTheory_SnFamGenAll_famGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.SnFam
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.SnFam.FamGen := by
  first | exact @GlobalTheory.SnFamGenAll.famGen | exact GlobalTheory.SnFamGenAll.famGen | (intros; apply GlobalTheory.SnFamGenAll.famGen <;> assumption)
end _root_.GlobalTheory.T
