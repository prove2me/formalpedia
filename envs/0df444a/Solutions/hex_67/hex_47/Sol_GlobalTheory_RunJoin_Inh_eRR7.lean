-- Prove2me | solution 1 for GlobalTheory.RunJoin.Inh.eRR7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:20:35.640888+00:00
-- url     : https://prove2.me/submissions/6f091b10-fe9e-4de9-a60c-83c1ad97e285

import Mathlib
import Definitions.hex_ec.hex_43.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_GrowthConstantBoundGcR
import Definitions.hex_0c.hex_3d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_PageSupportRows
import Definitions.hex_1b.hex_37.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FourthHypothesisOfParams
import Definitions.hex_2d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageOKRun
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.Survey.NumericBoundConstants
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
namespace GlobalTheory.RunJoin.Inh
theorem _root_.solution : WeightFamilies.RRv D 7 = D.host.rdE ^ 7 := by
  unfold WeightFamilies.RRv; exact_mod_cast Real.rpow_natCast D.host.rdE 7
end GlobalTheory.RunJoin.Inh
